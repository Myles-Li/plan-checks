import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Trial complexity of parallel planning. All ranks are zero based.
Queries may use arbitrary time stamps. The observation gives, at each
deadline, whether the prefix through that deadline was legal. -/
namespace Plan
noncomputable section
open Classical Finset
abbrev Graph (V : Type) := V → V → Prop
abbrev Query (V : Type) := V → ℕ
abbrev Reply := ℕ → Prop
abbrev Oracle (V : Type) := Query V → Reply
def obs {V : Type} (G : Graph V) : Oracle V :=
  fun p t => ∀ x y, G x y → p y ≤ t → p x < p y
def Safe {V : Type} (G : Graph V) (p : Query V) := ∀ x y, G x y → p x < p y

-- q is chosen at each node before any of its replies are visible.
def Tree (V : Type) : ℕ → ℕ → Type
  | 0, _ => Bool
  | r+1, Q => Σ q : Fin (Q+1), (Fin q.val → Query V) ×
      ((Fin q.val → Reply) → Tree V r (Q-q.val))
variable {V U W F : Type}
def run : (r Q : ℕ) → Tree V r Q → Oracle V → Bool
  | 0, _, a, _ => a
  | r+1, Q, a, o => run r (Q-a.1.val) (a.2.2 fun i => o (a.2.1 i)) o

def pull (q : Query U → Query V) (ans : Query U → Reply → Reply) :
    (r Q : ℕ) → Tree U r Q → Tree V r Q
  | 0, _, a => a
  | r+1, Q, a => ⟨a.1, fun i => q (a.2.1 i), fun b =>
      pull q ans r (Q-a.1.val) (a.2.2 fun i => ans (a.2.1 i) (b i))⟩

theorem run_pull (q : Query U → Query V) (ans : Query U → Reply → Reply)
    (r Q : ℕ) (a : Tree U r Q) (o : Oracle V) :
    run r Q (pull q ans r Q a) o = run r Q a (fun p => ans p (o (q p))) := by
  induction r generalizing Q with
  | zero => rfl
  | succ r ih => simp only [pull, run, ih]

def diff (x y : Bool) : ℕ := if x = y then 0 else 1
def score (g : W → Bool → Oracle V) (r Q : ℕ) (a : Tree V r Q) (w : W) :=
  diff (run r Q a (g w false)) (run r Q a (g w true))
def Hard [Fintype W] (g : W → Bool → Oracle V) (r d : ℕ) :=
  ∀ Q (a : Tree V r Q), (∑ w, score g r Q a w) * d ≤ Fintype.card W * Q

lemma sum_le {I : Type} [Fintype I] (f g : I → ℕ) (h : ∀ i, f i ≤ g i) :
    ∑ i, f i ≤ ∑ i, g i := by
  suffices ∀ s : Finset I, ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ne ih => rw [sum_insert ne, sum_insert ne]; exact Nat.add_le_add (h i) ih

variable [Fintype W] [Fintype F]
theorem Hard.post {g : W → Bool → Oracle V} {r d : ℕ} (h : Hard g r d)
    (q : Query U → Query V) (ans : Query U → Reply → Reply) :
    Hard (fun w b p => ans p (g w b (q p))) r d := by
  intro Q a
  simpa only [score, run_pull] using h Q (pull q ans r Q a)

-- For each single probe at most one value of the fresh symbol can
-- spoil the comparison, simultaneously for every old world and bit.
theorem liftRound {g : W → Bool → Oracle V} {r : ℕ} (h : Hard g r (Fintype.card F))
    (q : Query U → Query V) (ans : F → Query U → Reply → Reply)
    (sim : F → Oracle U) (guess : Query U → F)
    (ok : ∀ p f, f ≠ guess p → ∀ w b, ans f p (g w b (q p)) = sim f p) :
    Hard (fun (x : F × W) b p => ans x.1 p (g x.2 b (q p))) (r+1) (Fintype.card F) := by
  intro Q a
  let k := a.1.val
  let t := a.2.1
  let cont := a.2.2
  let G := fun (x : F × W) b p => ans x.1 p (g x.2 b (q p))
  let B := fun f => cont fun i => sim f (t i)
  let hit := fun f => ∑ i, if f = guess (t i) then 1 else 0
  let D := Fintype.card F
  let N := Fintype.card W
  have cost : ∑ f, hit f = k := by
    unfold hit
    rw [sum_comm]
    simp [k, Fintype.card_fin]
  have step (f : F) (w : W) :
      score G (r+1) Q a (f,w) ≤
      score (fun u => G (f,u)) r (Q-k) (B f) w + hit f := by
    by_cases eqs : ∀ i, f ≠ guess (t i)
    · have eq (b : Bool) : run (r+1) Q a (G (f,w) b) = run r (Q-k) (B f) (G (f,w) b) := by
        have e : (fun i => G (f,w) b (t i)) = (fun i => sim f (t i)) :=
          funext fun i => ok (t i) f (eqs i) w b
        change run r (Q-k) (cont _) _ = _
        rw [e]
      unfold score
      rw [eq, eq]
      exact Nat.le_add_right _ _
    · obtain ⟨i,hi⟩ := not_forall.mp eqs
      have pos : 1 ≤ hit f := by
        have aux := sum_le (fun j => if j = i then 1 else 0)
          (fun j => if f = guess (t j) then 1 else 0) (by
            intro j
            by_cases e : j = i
            · subst j; simp [not_not.mp hi]
            · simp [e])
        simpa [hit] using aux
      unfold score diff
      split <;> omega
  have col (f : F) : (∑ w, score G (r+1) Q a (f,w)) * D ≤
      N * (Q-k) + N * hit f * D := by
    have hh := Nat.mul_le_mul_right D (sum_le _ _ (step f))
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.add_mul] at hh
    exact hh.trans (Nat.add_le_add_right ((h.post q (ans f)) (Q-k) (B f)) _)
  change (∑ x, score G (r+1) Q a x) * D ≤ _
  rw [Fintype.sum_prod_type, sum_mul]
  refine (sum_le _ _ col).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, ← mul_sum,
      cost, Fintype.card_prod]
  have hk : k ≤ Q := Nat.le_of_lt_succ a.1.isLt
  change D * (N * (Q-k)) + N * k * D ≤ D * N * Q
  apply le_of_eq
  calc
    _ = D * N * ((Q-k) + k) := by ring
    _ = _ := by rw [Nat.sub_add_cancel hk]


abbrev Mask (m : ℕ) := Fin m → Bool
abbrev Fresh (k m : ℕ) := Fin k × Fin m
variable {k m : ℕ}
def add (G : Graph V) (H : Graph (V ⊕ U)) : Graph (V ⊕ U) :=
  fun x y => H x y ∨ ∃ a b, x = .inl a ∧ y = .inl b ∧ G a b

def combine (H : Graph (V ⊕ U)) (p : Query (V ⊕ U)) (o : Reply) : Reply :=
  fun t => obs H p t ∧ o t

theorem merge (G : Graph V) (H : Graph (V ⊕ U)) (p : Query (V ⊕ U)) :
    obs (add G H) p = combine H p (obs G (p ∘ Sum.inl)) := by
  funext t
  apply propext
  constructor
  · intro h
    exact ⟨fun x y e => h x y (.inl e),
      fun x y e => h (.inl x) (.inl y) (.inr ⟨x,y,rfl,rfl,e⟩)⟩
  · rintro ⟨s,u⟩ x y (e|⟨a,b,rfl,rfl,e⟩)
    · exact s x y e
    · exact u a b e

def guardEdges (c : V → ℕ) (f : Mask m) : Graph (V ⊕ Fresh k m)
  | .inl x, .inr z => c x ≤ z.1.val ∧ f z.2 = false
  | .inr z, .inl x => z.1.val < c x ∧ f z.2 = true
  | _, _ => False

def conflict (c : V → ℕ) (p : Query (V ⊕ Fresh k m)) (t : ℕ) :=
  ∃ x y, c x < c y ∧ p (.inl y) ≤ t ∧ p (.inl y) ≤ p (.inl x)

lemma forced (c : V → ℕ) (bd : ∀ x, c x ≤ k) (p : Query (V ⊕ Fresh k m))
    (f g : Mask m) (t u : ℕ) (h : conflict c p t) (tu : t ≤ u)
    (a : obs (guardEdges c f) p t) (b : obs (guardEdges c g) p u) : f = g := by
  obtain ⟨x,y,xy,yt,yx⟩ := h
  funext i
  let z : Fresh k m := (⟨c x,lt_of_lt_of_le xy (bd y)⟩,i)
  have readMask (v : Mask m) (s : ℕ) (ts : t ≤ s) (pass : obs (guardEdges c v) p s) :
      v i = true ↔ p (.inr z) < p (.inl y) := by
    constructor
    · exact fun hi => pass (.inr z) (.inl y) ⟨xy,hi⟩ (yt.trans ts)
    · intro early
      by_contra e
      have e' : v i = false := by cases b' : v i <;> simp_all
      have later := pass (.inl x) (.inr z) ⟨le_rfl,e'⟩ (by omega)
      omega
  have hh := (readMask f t le_rfl a).trans (readMask g u tu b).symm
  cases e : f i <;> cases d : g i <;> simp_all

theorem guardHard (G : W → Bool → Graph V) (c : V → ℕ)
    (bd : ∀ x, c x ≤ k) (ord : ∀ w b, Safe (G w b) c)
    {r : ℕ} (h : Hard (fun w b => obs (G w b)) r (2^m)) :
    Hard (fun (x : Mask m × W) b => obs (add (G x.2 b)
      (guardEdges (k:=k) c x.1))) (r+1) (2^m) := by
  let A := V ⊕ Fresh k m
  let bad := fun (p : Query A) (f : Mask m) => ∃ t, conflict c p t ∧ obs (guardEdges c f) p t
  let guess := fun (p : Query A) => if e : ∃ f, bad p f then e.choose else fun _ => false
  have unique (p : Query A) (f : Mask m) (hf : bad p f) : f = guess p := by
    have e : ∃ f, bad p f := ⟨f,hf⟩
    simp only [guess, dif_pos e]
    obtain ⟨t,ht,at'⟩ := hf
    obtain ⟨u,hu,au⟩ := e.choose_spec
    rcases le_total t u with a|a
    · exact forced c bd p _ _ t u ht a at' au
    · exact (forced c bd p _ _ u t hu a au at').symm
  let sim := fun f (p : Query A) t => obs (guardEdges c f) p t ∧ ¬conflict c p t
  have card : Fintype.card (Mask m) = 2^m := by simp [Mask]
  rw [← card] at h ⊢
  simp only [show ∀ (g : Graph V) (j : Graph A), obs (add g j) =
    fun p => combine j p (obs g (p ∘ Sum.inl)) from fun g j => funext (merge g j)]
  refine liftRound h (fun p => p ∘ Sum.inl) (fun f => combine (guardEdges c f)) sim guess ?_
  intro p f ne w b
  funext t
  apply propext
  constructor
  · rintro ⟨a,_⟩
    exact ⟨a,fun hc => ne (unique p f ⟨t,hc,a⟩)⟩
  · rintro ⟨a,hc⟩
    refine ⟨a,fun x y e yt => Nat.lt_of_not_ge fun hy => ?_⟩
    exact hc ⟨x,y,ord w b x y e,yt,hy⟩


-- a is the number of consecutive hidden links. There are a+1 anchors.
def offset (b : Bool) (i : ℕ) : ℕ := if b then i else 0

structure Core (a m r t : ℕ) (d : Bool → ℕ) (l : Bool → ℕ → ℕ) where
  V : Type
  W : Type
  [fv : Fintype V]
  [fw : Fintype W]
  nw : Nonempty W
  size : Fintype.card V + a*m = (a+1)*(t+1) + (a*2^r)*m
  c : V → ℕ
  bd : ∀ x, c x ≤ a*2^r
  G : W → Bool → Graph V
  ord : ∀ w b, Safe (G w b) c
  hard : Hard (fun w b => obs (G w b)) r (2^m)
  anchor : ℕ → V
  bead : ℕ → ℕ → V
  head : ∀ i, bead i 0 = anchor i
  coord : ∀ i j, c (bead i j) = c (anchor i)
  links : ∀ w b i, i < a → l b i + t < l b (i+1) → G w b (bead i t) (anchor (i+1))
  level : W → Bool → Query V
  span : ∀ w b x, level w b x ≤ 2*r + d b
  safe : ∀ w b, Safe (G w b) (level w b)
  timed : ∀ w b i j, i ≤ a → j ≤ t → level w b (bead i j) = r + l b i + j
  mark : ∀ w b i, i ≤ a → level w b (anchor i) = r + l b i

attribute [instance] Core.fv Core.fw
variable {t : ℕ} {d : Bool → ℕ} {l : Bool → ℕ → ℕ}
def base (a m : ℕ) (bd' : ∀ b i, i ≤ a → l b i + t ≤ d b) : Core a m 0 t d l where
  V := Fin (a+1) × Fin (t+1)
  W := Unit
  nw := inferInstance
  size := by simp
  c := fun x => x.1.val
  bd := by intro x; simp; omega
  G := fun _ b x y => l b x.1.val + t < l b y.1.val ∧ x.1.val < y.1.val
  ord := fun _ _ _ _ h => h.2
  hard := by intro Q t; change Bool at t; simp [score, run, diff]
  anchor := fun i => (⟨min i a, by omega⟩,0)
  bead := fun i j => (⟨min i a, by omega⟩,⟨min j t,by omega⟩)
  head := by intro i; simp
  coord := by intro i j; rfl
  timed := by intro w b i j hi hj; simp [min_eq_left hi,min_eq_left hj]
  links := by intro w b i hi h; simp [min_eq_left hi.le,min_eq_left (show i+1 ≤ a by omega),h]
  level := fun _ b i => l b i.1.val + i.2.val
  span := by intro w b x; have := bd' b x.1.val (by omega); dsimp; omega
  safe := by intro w b x y e; dsimp; omega
  mark := by intro w b i hi; simp [min_eq_left hi]

variable {a r : ℕ}
def grow (C : Core a m r t d l) : Core a m (r+1) t d l where
  V := C.V ⊕ Fresh (a*2^r) m
  W := Mask m × C.W
  nw := by let _ := C.nw; exact inferInstance
  size := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_succ]
    have h := C.size
    rw [← Nat.mul_assoc a, Nat.mul_right_comm (a*2^r) 2 m]
    omega
  c := Sum.elim (fun x => 2*C.c x) (fun z => 2*z.1.val+1)
  bd := by
    rw [pow_succ, ← Nat.mul_assoc a]
    rintro (x|z)
    · have := C.bd x; dsimp; omega
    · have := z.1.isLt; dsimp; omega
  G := fun x b => add (C.G x.2 b) (guardEdges C.c x.1)
  ord := by
    rintro x b i j (h|⟨u,v,rfl,rfl,e⟩)
    · cases i <;> cases j <;> simp [guardEdges] at h ⊢ <;> omega
    · have := C.ord x.2 b u v e; dsimp; omega
  hard := guardHard C.G C.c C.bd C.ord C.hard
  anchor := fun i => Sum.inl (C.anchor i)
  bead := fun i j => Sum.inl (C.bead i j)
  head := by intro i; simp [C.head]
  coord := by intro i j; simp [C.coord]
  timed := by intro w b i j hi hj; simp [C.timed w.2 b i j hi hj]; omega
  links := fun w b i hi e => .inr ⟨_,_,rfl,rfl,C.links w.2 b i hi e⟩
  level := fun x b => Sum.elim (fun v => C.level x.2 b v + 1)
    (fun z => if x.1 z.2 then 0 else 2*(r+1)+d b)
  span := by
    rintro x b (i|z)
    · have := C.span x.2 b i; dsimp; omega
    · dsimp; split <;> omega
  safe := by
    rintro x b i j (h|⟨u,v,rfl,rfl,e⟩)
    · cases i with
      | inl i =>
        cases j with
        | inl j => contradiction
        | inr z =>
          have eq : x.1 z.2 = false := h.2
          have := C.span x.2 b i
          simp [eq]; omega
      | inr z =>
        cases j with
        | inr y => contradiction
        | inl j =>
          have eq : x.1 z.2 = true := h.2
          simp [eq]
    · have := C.safe x.2 b u v e; dsimp; omega
  mark := by intro w b i h; simp [C.mark w.2 b i h]; omega

def build (a m : ℕ) (bd' : ∀ b i, i ≤ a → l b i + t ≤ d b) : (r : ℕ) → Core a m r t d l
  | 0 => base a m bd'
  | r+1 => grow (build a m bd' r)


abbrev All (C : Core a m r t d l) := C.V ⊕ (Bool × Fin r)
def tails (C : Core a m r t d l) : Graph (All C)
  | .inr (false,_), .inl y => ∃ j, j ≤ a ∧ y = C.anchor j
  | .inl x, .inr (true,_) => ∃ j, j ≤ a ∧ x = C.bead j t
  | .inl x, .inl y => ∃ i j, i ≤ a ∧ j < t ∧ x = C.bead i j ∧ y = C.bead i (j+1)
  | .inr (b,i), .inr (d,j) => b = d ∧ i.val < j.val
  | _, _ => False
def family (C : Core a m r t d l) (w : C.W) (b : Bool) := add (C.G w b) (tails C)
def pad (C : Core a m r t d l) (p : Query C.V) (endAt : ℕ) : Query (All C)
  | .inl x => p x
  | .inr (false,i) => i.val
  | .inr (true,i) => endAt + 1 + i.val

theorem pad_safe (C : Core a m r t d l) (w : C.W) (b : Bool) (p : Query C.V) (e : ℕ)
    (s : Safe (C.G w b) p) (bounds : ∀ j, j ≤ a → r ≤ p (C.anchor j) ∧ p (C.bead j t) ≤ e)
    (internal : ∀ i j, i ≤ a → j < t → p (C.bead i j) < p (C.bead i (j+1))) :
    Safe (family C w b) (pad C p e) := by
  rintro i j (t|⟨u,v,rfl,rfl,g⟩)
  · rcases i with x|⟨_|_,i⟩ <;> rcases j with y|⟨_|_,j⟩ <;>
      simp [tails,pad] at t ⊢ <;> first | omega | (obtain ⟨j,h,rfl⟩ := t; have := bounds j h; omega) | (obtain ⟨i,hi,j,hj,rfl,rfl⟩ := t; exact internal i j hi hj)
  · exact s u v g

def Fits (G : Graph V) (n : ℕ) := ∃ p, Safe G p ∧ ∀ i, p i < n

lemma chain_le (f : ℕ → ℕ) (n : ℕ) (s : ∀ i, i < n → f i < f (i+1)) :
    f 0 + n ≤ f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := s n (by omega)
    have := ih (fun i hi => s i (by omega))
    omega

theorem tall (C : Core a m r t d l) (P : Graph (All C)) (u z len : ℕ)
    (hu : u ≤ a) (hz : z ≤ a) (tails' : ∀ x y, tails C x y → P x y)
    (forced' : ∀ p, Safe P p → p (.inl (C.anchor u)) + len ≤ p (.inl (C.bead z t))) :
    ¬ Fits P (2*r+len) := by
  rintro ⟨p,s,h⟩
  let A := fun i => p (.inl (C.anchor i))
  let B := p (.inl (C.bead z t))
  have mid : A u + len ≤ B := forced' p s
  have left (i : Fin r) : i.val ≤ p (.inr (false,i)) := by
    let f := fun j => p (.inr (false,⟨min j i.val,by omega⟩))
    have l := chain_le f i.val (by
      intro j hj
      apply s
      apply tails'
      simp [tails]; omega)
    simp [f] at l
    omega
  have right (i : Fin r) : B + 1 + i.val ≤ p (.inr (true,i)) := by
    let f := fun j => p (.inr (true,⟨min j i.val,by omega⟩))
    have l := chain_le f i.val (by
      intro j hj
      apply s
      apply tails'
      simp [tails]; omega)
    have g : B < f 0 := s _ _ (tails' _ _ ⟨z,hz,rfl⟩)
    have e : f i.val = p (.inr (true,i)) := by simp [f]
    omega
  by_cases e : r = 0
  · have hh : B < 2*r+len := h _
    omega
  let i : Fin r := ⟨r-1,by omega⟩
  have ii : i.val = r-1 := rfl
  have l := left i
  have k' : p (.inr (false,i)) < A u := s _ _ (tails' _ _ ⟨u,hu,rfl⟩)
  have u := right i
  have v := h (.inr (true,i))
  omega

theorem hardFamily (C : Core a m r t d l) :
    Hard (fun w b => obs (family C w b)) r (2^m) := by
  have hh := C.hard.post (fun p : Query (All C) => p ∘ Sum.inl) (combine (tails C))
  simpa only [family, show ∀ g : Graph C.V, obs (add g (tails C)) =
    fun p => combine (tails C) p (obs g (p ∘ Sum.inl)) from fun g => funext (merge g _)] using hh

theorem low (C : Core a m r t d l) (w : C.W) (b : Bool) (bound : ∀ i, i ≤ a → l b i + t ≤ d b) :
    Fits (family C w b) (2*r+1+d b) := by
  refine ⟨pad C (C.level w b) (r+d b),pad_safe C w b _ _ (C.safe w b) ?_ ?_,?_⟩
  · intro j hj; rw [C.mark w b j hj,C.timed w b j t hj le_rfl]; have := bound j hj; omega
  · intro i j hi hj; rw [C.timed w b i j hi hj.le,C.timed w b i (j+1) hi hj]; omega
  · rintro (x|⟨_|_,i⟩)
    · have := C.span w b x; simp [pad]; omega
    · simp [pad]; omega
    · simp [pad]; omega

theorem size (C : Core a m r t d l) :
    Fintype.card (All C) = 2*r+(a+1)*(t+1) + a*(2^r-1)*m := by
  have pos : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
  have e : a*2^r*m = a*(2^r-1)*m + a*m := by
    calc
      _ = a*((2^r-1)+1)*m := by rw [Nat.sub_add_cancel pos]
      _ = _ := by ring
  simp only [All, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have := C.size
  omega

theorem sharedOrder (C : Core a m r t d l) :
    ∃ p, ∀ w b, Safe (family C w b) p := by
  let K := 2*r+d false+1
  let w₀ := C.nw.some
  let p := fun x => C.c x * K + C.level w₀ false x + r
  refine ⟨pad C p (a*2^r*K+K+r),fun w b => pad_safe _ _ _ _ _ ?_ ?_ ?_⟩
  · intro x y e
    have u := Nat.mul_le_mul_right K (show C.c x + 1 ≤ C.c y from C.ord w b x y e)
    rw [Nat.add_mul,one_mul] at u
    have h : C.level w₀ false x < K := Nat.lt_succ_of_le (C.span w₀ false x)
    unfold p; omega
  · intro j _
    have u := Nat.mul_le_mul_right K (C.bd (C.bead j t))
    have h : C.level w₀ false (C.bead j t) < K := Nat.lt_succ_of_le (C.span w₀ false _)
    unfold p; omega
  · intro i j hi hj
    unfold p
    rw [C.coord,C.coord,C.timed w₀ false i j hi hj.le,C.timed w₀ false i (j+1) hi hj]
    omega


-- Counting version of the randomized bound. A finite tape distribution
-- can be represented by repeating deterministic strategies.
def point (x b : Bool) := if x = b then 1 else 0
lemma pair (x y : Bool) :
    point x false + point y true ≤ 1 + diff x y := by
  cases x <;> cases y <;> decide

theorem budget {I : Type} [Fintype I] [Nonempty I] [Nonempty W]
    {g : W → Bool → Oracle V} {d Q : ℕ} (h : Hard g r d) (A : I → Tree V r Q)
    (ok : ∀ w b, 2 * Fintype.card I ≤
      3 * ∑ i, point (run r Q (A i) (g w b)) b) : d ≤ 3*Q := by
  let M := Fintype.card I
  let N := Fintype.card W
  have lo (w : W) : M ≤ 3 * ∑ i, score g r Q (A i) w := by
    have aux := sum_le _ _ (fun i => pair (run r Q (A i) (g w false)) (run r Q (A i) (g w true)))
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at aux
    simp only [Nat.cast_id] at aux
    unfold M score
    have := ok w false
    have := ok w true
    omega
  have ll := Nat.mul_le_mul_right d (sum_le _ _ lo)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_comm, Nat.mul_assoc 3, sum_mul] at ll
  have uu := sum_le _ _ (fun i => h Q (A i))
  rw [sum_const, card_univ, nsmul_eq_mul] at uu
  have h' : N*M*d ≤ N*M*(3*Q) := calc
    _ ≤ _ := ll
    _ ≤ 3 * (M * (N * Q)) := Nat.mul_le_mul_left 3 uu
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h' (Nat.mul_pos Fintype.card_pos Fintype.card_pos)

-- All the required properties hold simultaneously for every r, a, m.
theorem discoveryLower (r a m : ℕ) :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (_ : Nonempty W)
      (G : W → Bool → Graph V),
      Fintype.card V = 2*r+(a+1)*(0+1) + a*(2^r-1)*m ∧
      (∃ p, ∀ w b, Safe (G w b) p) ∧
      (∀ w b, Fits (G w b) (2*r+1+offset b a)) ∧
      (∀ w, ¬Fits (G w true) (2*r+a)) ∧
      Hard (fun w b => obs (G w b)) r (2^m) := by
  have bound : ∀ b i, i ≤ a → offset b i ≤ offset b a := by intro b i h; cases b <;> simp [offset,h]
  let C := build (t:=0) (l:=offset) a m bound r
  refine ⟨All C,C.W,inferInstance,C.fw,C.nw,family C,size C,sharedOrder C,fun w b => low C w b (bound b),?_,hardFamily C⟩
  intro w
  apply tall C _ 0 a a (by omega) le_rfl (fun x y h => .inl h)
  intro p s
  rw [C.head]
  exact chain_le (fun i => p (.inl (C.anchor i))) a fun i hi =>
    s _ _ (.inr ⟨_,_,rfl,rfl,by simpa only [C.head] using C.links w true i hi (by simp [offset])⟩)

-- Transitive closure changes neither the prefix answers nor the plans.
theorem closureObs (G : Graph V) : obs (Relation.TransGen G) = obs G := by
  funext p t
  apply propext
  constructor
  · exact fun h x y e => h x y (.single e)
  · intro h x y e
    induction e with
    | single e => exact h _ _ e
    | tail _ last ih =>
      intro hy
      have s := h _ _ last hy
      exact lt_trans (ih (le_trans (le_of_lt s) hy)) s

theorem closureSafe (G : Graph V) (p : Query V) :
    Safe (Relation.TransGen G) p ↔ Safe G p := by
  constructor
  · exact fun h x y e => h x y (.single e)
  · intro h x y e
    induction e with
    | single e => exact h _ _ e
    | tail _ last ih => exact lt_trans ih (h _ _ last)
#print axioms discoveryLower
#print axioms budget
#print axioms closureObs
#print axioms closureSafe


section Upper
variable {n : ℕ}
def Ideal (G : Graph V) (s : V → Prop) := ∀ x y, G x y → s y → s x
def stable (s : Fin n → Prop) (i : Fin n) : ℕ := if s i then i.val else n+i.val

theorem stableTest (G : Graph (Fin n)) (ord : Safe G Fin.val) (s : Fin n → Prop) :
    Function.Injective (stable s) ∧ (Safe G (stable s) ↔ Ideal G s) := by
  constructor
  · intro i j e
    unfold stable at e; split_ifs at e <;> omega
  constructor
  · intro h i j g sj
    have := h i j g
    unfold stable at this; split_ifs at this <;> first | assumption | omega
  · intro h i j g
    have := ord i j g
    have := h i j g
    unfold stable; split_ifs <;> first | omega | tauto

def radius (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => 2*radius m r + 1 + m

theorem reach (m r : ℕ) : radius m r = (2^r-1)*(m+1) := by
  induction r with
  | zero => simp [radius]
  | succ r ih =>
    have pos : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
    have e : 2^(r+1)-1 = 2*(2^r-1)+1 := by rw [pow_succ]; omega
    rw [radius, ih, e]; ring

def cut (K : Graph (Fin n)) (i j : Fin n) (D : ℕ) (f : Mask m) (x : Fin n) : Prop :=
  x.val < i.val ∨ x = j ∨ (i.val < x.val ∧ x.val < j.val ∧
    if x.val ≤ i.val+D then ¬K i x
    else if j.val ≤ x.val+D then K x j
    else ∃ z : Fin m, z.val = x.val-(i.val+D+1) ∧ f z = true)

theorem cutStep (G K : Graph (Fin n)) (ord : Safe G Fin.val)
    (tr : ∀ x y z, G x y → G y z → G x z)
    (D : ℕ) (known : ∀ x y, x.val < y.val → y.val ≤ x.val+D → (K x y ↔ G x y))
    (i j : Fin n) (ij : i.val < j.val) (near : j.val ≤ i.val + (2*D+1+m)) :
    (∀ f : Mask m, ¬Ideal G (cut K i j D f)) ↔ G i j := by
  constructor
  · intro no
    by_contra ng
    let f : Mask m := fun z => decide (∃ y : Fin n, y.val = i.val+D+1+z.val ∧ G y j)
    let s := cut K i j D f
    have mid (x : Fin n) (ix : i.val < x.val) (xj : x.val < j.val) :
        s x ↔ (G x j ∨ x.val ≤ i.val+D ∧ ¬G i x) := by
      have ex : x ≠ j := by omega
      simp only [s,cut,not_lt_of_ge ix.le,ex,ix,xj,false_or,true_and]
      split
      next l =>
        rw [known i x ix l]
        exact ⟨fun a => .inr ⟨l,a⟩,fun h => h.elim (fun g t => ng (tr _ _ _ t g)) And.right⟩
      next l =>
        split
        next h => simp [known x j xj h,l]
        next h =>
          constructor
          · rintro ⟨z,hz,b⟩
            simp only [f,decide_eq_true_eq] at b
            obtain ⟨y,hy,g⟩ := b
            have : y = x := by omega
            exact .inl (this ▸ g)
          · rintro (g|u)
            · refine ⟨⟨x.val-(i.val+D+1),by omega⟩,rfl,?_⟩
              exact decide_eq_true ⟨x,by dsimp; omega,g⟩
            · exact (l u.1).elim
    apply no f
    intro x y g hy
    have xy := ord x y g
    by_cases xi : x.val < i.val
    · exact .inl xi
    have help (gx : G x j) : s x := by
      have neq : x ≠ i := by rintro rfl; exact ng gx
      exact (mid x (by omega) (ord _ _ gx)).mpr (.inl gx)
    rcases hy with lt|rfl|⟨iy,yj,tail⟩
    · omega
    · exact help g
    · rcases (mid y iy yj).mp (.inr (.inr ⟨iy,yj,tail⟩)) with e|⟨l,b⟩
      · exact help (tr _ _ _ g e)
      · have neq : x ≠ i := by rintro rfl; exact b g
        exact (mid x (by omega) (by omega)).mpr (.inr ⟨by omega,fun t => b (tr _ _ _ t g)⟩)
  · intro g f h
    have a := h i j g (.inr (.inl rfl))
    rcases a with a|a|a <;> omega

-- One batch of tests uses only answers at smaller radius.
def learn (G : Graph (Fin n)) (m : ℕ) : ℕ → Graph (Fin n)
  | 0 => fun _ _ => False
  | r+1 => fun i j =>
    if j.val ≤ i.val+radius m r then learn G m r i j
    else j.val ≤ i.val+radius m (r+1) ∧
      ∀ f : Mask m, ¬Safe G (stable (cut (learn G m r) i j (radius m r) f))

theorem recover (G : Graph (Fin n)) (ord : Safe G Fin.val)
    (tr : ∀ x y z, G x y → G y z → G x z) (m r : ℕ)
    (x y : Fin n) (near : y.val ≤ x.val + radius m r) :
    learn G m r x y ↔ G x y := by
  induction r generalizing x y with
  | zero =>
    simp only [radius] at near
    exact ⟨False.elim,fun g => False.elim (by have := ord _ _ g; omega)⟩
  | succ r ih =>
    rw [learn]
    dsimp only
    split
    next h => exact ih x y h
    next h =>
      simp only [near,true_and,(stableTest G ord _).2]
      exact cutStep G _ ord tr _ (fun i j _ t => ih i j t) x y (by omega) (by rwa [radius] at near)

theorem discoveryUpper (G : Graph (Fin n)) (ord : Safe G Fin.val)
    (tr : ∀ x y z, G x y → G y z → G x z) (m r : ℕ)
    (large : n ≤ (2^r-1)*(m+1)+1) : learn G m r = G := by
  funext x y
  exact propext (recover G ord tr m r x y (by rw [reach]; omega))
#print axioms discoveryUpper
#print axioms stableTest
end Upper


section Certificates
def Links (G : Graph V) (v : ℕ → V) (k : ℕ) :=
  ∀ i, i < k → G (v i) (v (i+1))
def Aligned (L : Query V) (v : ℕ → V) (k : ℕ) :=
  ∀ i, i ≤ k → L (v i) = i

theorem critical (G : Graph V) (L : Query V) (k : ℕ) (s : Safe G L) (bd : ∀ i, L i ≤ k) :
    (¬Fits G k) ↔ ∃ v, Aligned L v k ∧ Links G v k := by
  constructor
  · intro h
    let hit := fun x => ∃ v, Aligned L v (L x) ∧ Links G v (L x) ∧ v (L x) = x
    have first (x) (e : L x = 0) : hit x := by
      refine ⟨fun _ => x,fun i hi => by dsimp; omega,fun i hi => by omega,rfl⟩
    have extend (x y) (xy : G x y) (a' : L y = L x + 1) (hx : hit x) : hit y := by
      obtain ⟨v,al,ln,eq⟩ := hx
      refine ⟨fun i => if i ≤ L x then v i else y,?_,?_,if_neg (by omega)⟩
      · intro i hi; dsimp; split
        next e => exact al i e
        next => omega
      · intro i hi; dsimp; split_ifs
        · exact ln i (by omega)
        · have : i = L x := by omega
          rw [this,eq]; exact xy
        all_goals omega
    by_contra ne
    apply h
    refine ⟨fun x => if hit x then L x else L x - 1,?_,?_⟩
    · intro x y e
      have := s x y e
      have u := extend x y e
      dsimp only
      by_cases xx : hit x
      · rw [if_pos xx]
        by_cases yy : hit y
        · rw [if_pos yy]; omega
        · rw [if_neg yy]
          have z : L y ≠ L x+1 := fun ee => yy (u ee xx)
          omega
      · rw [if_neg xx]
        have z := mt (first x) xx
        split <;> omega
    · intro x
      have := bd x
      dsimp; split
      next hx =>
        by_contra nk
        have ex : L x = k := by omega
        subst k
        obtain ⟨v,hv,hv',_⟩ := hx
        exact ne ⟨v,hv,hv'⟩
      next hx =>
        have nz := mt (first x) hx
        omega
  · rintro ⟨v,_,l⟩ ⟨p,u,b⟩
    have lower := chain_le (p ∘ v) k (fun i hi => u _ _ (l i hi))
    have := b (v k)
    simp only [Function.comp_apply] at lower
    omega

-- These relations specify the serializations. For the boundary swap
-- it suffices to specify all comparisons between distinct layers.
def Pass (G T : Graph V) := ∀ x y, G x y → T x y
def refineBy (L t : Query V) (x y : V) := L x < L y ∨ L x = L y ∧ t x < t y
def exceptPair (L : Query V) (u v : V) (T : Graph V) :=
  ∀ x y, L x < L y → (¬T x y ↔ x = u ∧ y = v)
def accept (G : Graph V) (L t : Query V) (k : ℕ) (sw : ℕ → Graph V) :=
  Pass G (refineBy L t) ∧ Pass G (fun x y => L x < L y ∨ L x = L y ∧ t y < t x) ∧
  ∀ i, i < k → ¬Pass G (sw i)
theorem verify (G : Graph V) (L t : Query V) (k : ℕ) (v : ℕ → V) (al : Aligned L v k)
    (sw : ℕ → Graph V) (spec : ∀ i, i < k → exceptPair L (v i) (v (i+1)) (sw i)) :
    accept G L t k sw ↔ Safe G L ∧ Links G v k := by
  constructor
  · rintro ⟨a',b,c⟩
    have s : Safe G L := by
      intro x y g
      have := a' x y g
      have := b x y g
      unfold refineBy at *
      omega
    refine ⟨s,fun i hi => ?_⟩
    by_contra h
    apply c i hi
    intro x y e
    by_contra no
    obtain ⟨rfl,rfl⟩ := (spec i hi x y (s x y e)).mp no
    exact h e
  · rintro ⟨s,l⟩
    refine ⟨fun x y g => .inl (s x y g),fun x y g => .inl (s x y g),?_⟩
    intro i hi p
    have e : L (v i) < L (v (i+1)) := by rw [al i (by omega),al _ hi]; omega
    exact (spec i hi _ _ e).mpr ⟨rfl,rfl⟩ (p _ _ (l i hi))

-- A test on two adjacent layers with one inversion can expose
-- only one missing pair of a complete middle rectangle.
def Exposes (p : Query V) (X : U → V) (Y : F → V) (i : U) (j : F) :=
  p (Y j) < p (X i) ∧ ∀ u v, p (Y v) < p (X u) → u = i ∧ v = j
omit [Fintype F] in
theorem onlyOne (p : Query V) (X : U → V) (Y : F → V) (i u : U) (j v : F)
    (h : Exposes p X Y i j) (g : Exposes p X Y u v) : u = i ∧ v = j :=
  h.2 u v g.1

#print axioms critical
#print axioms verify
end Certificates


section Monotone
-- Feasibility and all one-layer promotion checks at the set level.
def Before (L : Query V) (k : ℕ) (x : V) := L x < k
def Ready (E : V → (V → Prop) → Prop) (L : Query V) :=
  ∀ x, E x (Before L (L x))
def Mono (E : V → (V → Prop) → Prop) :=
  ∀ x (s t : V → Prop), (∀ y, s y → t y) → E x s → E x t
def Early (E : V → (V → Prop) → Prop) (L : Query V) :=
  Ready E L ∧ ∀ x, 0 < L x → ¬E x (Before L (L x - 1))

theorem earliest (E : V → (V → Prop) → Prop) (mon : Mono E) (L : Query V) :
    Early E L ↔ Ready E L ∧ ∀ p, Ready E p → ∀ x, L x ≤ p x := by
  constructor
  · rintro ⟨f,w⟩
    refine ⟨f,fun p a' x => ?_⟩
    suffices ∀ t, ∀ i, p i < t → L i ≤ p i from this (p x+1) x (by omega)
    intro t
    induction t with
    | zero => intros; omega
    | succ t ih =>
      intro i hi
      by_contra late
      apply w i (by omega)
      apply mon _ _ _ _ (a' i)
      intro j hj
      unfold Before at *
      have := ih j (by omega)
      omega
  · rintro ⟨f,b⟩
    refine ⟨f,fun x hx en => ?_⟩
    let p := fun i => if i = x then L x-1 else L i
    have e : Ready E p := by
      intro i
      by_cases ix : i = x
      · subst i
        apply mon _ _ _ _ en
        intro j hj
        simp only [Before,p,if_true] at *
        split <;> subst_vars <;> omega
      · apply mon _ _ _ _ (f i)
        intro j hj
        simp only [Before,p,if_neg ix] at *
        split <;> subst_vars <;> omega
    have := b p e x
    simp [p] at this
    omega
#print axioms earliest
end Monotone


-- Two alternating families with the SAME known optimal length.
def parity (b : Bool) (i : ℕ) := if b then (i+1)%2 else i%2

theorem knownHeight (r a m : ℕ) (ha : 2 ≤ a) :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (_ : Nonempty W)
      (G : W → Bool → Graph V),
      Fintype.card V = 2*r+(a+1)*(0+1) + a*(2^r-1)*m ∧
      (∃ p, ∀ w b, Safe (G w b) p) ∧
      (∀ w b, Fits (G w b) (2*r+2) ∧ ¬ Fits (G w b) (2*r+1)) ∧
      (∀ w u, ¬ Fits (fun x y => G w false x y ∨ G u true x y) (2*r+a)) ∧
      Hard (fun w b => obs (G w b)) r (2^m) := by
  have bound : ∀ b i, i ≤ a → parity b i ≤ 1 := by intro b i _; unfold parity; split <;> omega
  let C := build (t:=0) (l:=parity) (d:=fun _ => 1) a m bound r
  refine ⟨All C,C.W,inferInstance,C.fw,C.nw,family C,size C,sharedOrder C,?_,?_,hardFamily C⟩
  · intro w b
    refine ⟨low C w b (bound b),?_⟩
    let i := if b then 1 else 0
    have si : i < a := by unfold i; split <;> omega
    apply tall C _ i (i+1) 1 si.le si (fun x y h => .inl h)
    intro p s
    rw [C.head, ← C.head i]
    exact s _ _ (.inr ⟨_,_,rfl,rfl,C.links w b i si (by cases b <;> simp [i,parity])⟩)
  · intro w u
    apply tall C _ 0 a a (by omega) le_rfl (fun x y h => .inl (.inl h))
    intro p s
    rw [C.head]
    apply chain_le (fun j => p (.inl (C.anchor j))) a
    intro i hi
    rw [← C.head i]
    apply s
    by_cases e : i%2 = 0
    · exact .inl (.inr ⟨_,_,rfl,rfl,C.links w false i hi (by simp [parity]; omega)⟩)
    · exact .inr (.inr ⟨_,_,rfl,rfl,C.links u true i hi (by simp [parity]; omega)⟩)
#print axioms knownHeight


def stretch (t : ℕ) (b : Bool) (i : ℕ) := offset b i * (t+1)

theorem approximate (r a m t : ℕ) :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (_ : Nonempty W)
      (G : W → Bool → Graph V),
      Fintype.card V = 2*r+(a+1)*(t+1) + a*(2^r-1)*m ∧
      (∃ p, ∀ w b, Safe (G w b) p) ∧
      (∀ w b, Fits (G w b) (2*r+1+(stretch t b a + t))) ∧
      (∀ w, ¬Fits (G w true) (2*r+(a*(t+1)+t))) ∧
      Hard (fun w b => obs (G w b)) r (2^m) := by
  have bound : ∀ b i, i ≤ a → stretch t b i + t ≤ stretch t b a + t := by
    intro b i h
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (show offset b i ≤ offset b a by
      cases b <;> simp [offset,h])) _
  let C := build (t:=t) (l:=stretch t) (d:=fun b => stretch t b a+t) a m bound r
  refine ⟨All C,C.W,inferInstance,C.fw,C.nw,family C,size C,sharedOrder C,
    fun w b => low C w b (bound b),?_,hardFamily C⟩
  intro w
  apply tall C _ 0 a _ (by omega) le_rfl (fun _ _ h => .inl h)
  intro p s
  let A := fun i => p (.inl (C.anchor i))
  have internal (i : ℕ) (hi : i ≤ a) : A i + t ≤ p (.inl (C.bead i t)) := by
    have u := chain_le (fun j => p (.inl (C.bead i j))) t
      (fun j hj => s _ _ (.inl ⟨i,j,hi,hj,rfl,rfl⟩))
    simpa only [C.head] using u
  have span (j : ℕ) (hj : j ≤ a) : A 0 + j*(t+1) ≤ A j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have first := ih (by omega)
      have e := internal j (by omega)
      have edge : p (.inl (C.bead j t)) < A (j+1) :=
        s _ _ (.inr ⟨_,_,rfl,rfl,C.links w true j hj (by simp [stretch,offset,Nat.add_mul])⟩)
      rw [Nat.succ_mul]
      omega
  have hh := span a le_rfl
  have g := internal a le_rfl
  unfold A at *
  omega
#print axioms approximate


-- The demonstration supplies the missing direction, even when it
-- interleaves layers. Only the reverse-within-layer test is charged.
def certified (G : Graph V) (L t : Query V) (k : ℕ) (sw : ℕ → Graph V) :=
  Pass G (fun x y => L x < L y ∨ L x = L y ∧ t y < t x) ∧
  ∀ i, i < k → ¬Pass G (sw i)
theorem verifySharp (G : Graph V) (L t : Query V) (demo : Safe G t)
    (k : ℕ) (v : ℕ → V) (al : Aligned L v k)
    (sw : ℕ → Graph V) (spec : ∀ i, i < k → exceptPair L (v i) (v (i+1)) (sw i)) :
    certified G L t k sw ↔ Safe G L ∧ Links G v k := by
  rw [← verify G L t k v al sw spec]
  constructor
  · rintro ⟨ok,rest⟩
    refine ⟨?_,ok,rest⟩
    intro x y e
    rcases ok x y e with g|g
    · exact .inl g
    · exact .inr ⟨g.1,demo x y e⟩
  · exact And.right

section Peeling
def interior (G : Graph V) (x : V) := (∃ y, G y x) ∧ ∃ z, G x z
def coreRel (G : Graph V) : Graph V := fun x y => G x y ∧ interior G x ∧ interior G y

theorem peelStep (G : Graph V) (k : ℕ) (hk : 0 < k) :
    Fits G (k+2) ↔ Fits (coreRel G) k := by
  constructor
  · rintro ⟨p,s,h⟩
    refine ⟨fun x => if interior G x then p x - 1 else 0,?_,?_⟩
    · rintro x y ⟨e,hx,hy⟩
      obtain ⟨z,hz⟩ := hx.1
      have := s z x hz
      have := s x y e
      dsimp only; rw [if_pos hx,if_pos hy]; omega
    · intro x
      dsimp only
      split
      next hx =>
        obtain ⟨z,hz⟩ := hx.2
        have := s x z hz
        have := h z
        omega
      next => exact hk
  · rintro ⟨p,s,h⟩
    refine ⟨fun x => if ∃ y, G y x then (if ∃ z, G x z then p x+1 else k+1) else 0,?_,?_⟩
    · intro x y e
      have high := h x
      have mid : (∃ z, G z x) → (∃ z, G y z) → p x < p y :=
        fun a b => s x y ⟨e,⟨a,⟨y,e⟩⟩,⟨⟨x,e⟩,b⟩⟩
      dsimp only
      rw [if_pos (show ∃ z, G z y from ⟨x,e⟩)]
      by_cases a' : ∃ z, G z x
      · rw [if_pos a',if_pos (show ∃ z, G x z from ⟨y,e⟩)]
        split
        next b => have := mid a' b; omega
        next => omega
      · rw [if_neg a']; split <;> omega
    · intro x
      have := h x
      dsimp only
      split_ifs <;> omega

def strip (G : Graph V) : ℕ → Graph V
  | 0 => G
  | i+1 => coreRel (strip G i)

theorem peelRounds (G : Graph V) (k r : ℕ) (hk : 0 < k) :
    Fits G (k+2*r) ↔ Fits (strip G r) k := by
  induction r generalizing k with
  | zero => simp [strip]
  | succ i ih =>
    rw [strip, ← peelStep _ _ hk, ← ih (k+2) (by omega)]
    rw [show k+2*(i+1) = k+2+2*i by omega]

-- Rank an item with a local successor first, a local predecessor last,
-- otherwise by its own interval. Only edges inside intervals are needed.
def assign (G : Graph V) (block : Query V) (k : ℕ) (x : V) :=
  if ∃ z, block x = block z ∧ G x z then 0
  else if ∃ y, block y = block x ∧ G y x then k else block x

theorem residual (G : Graph V) (short : Fits G 2) (block : Query V) (k : ℕ)
    (pos : 0 < k) (bd : ∀ x, block x ≤ k) (mono : ∀ x y, G x y → block x ≤ block y) :
    Safe G (assign G block k) ∧ ∀ x, assign G block k x ≤ k := by
  obtain ⟨p,s,b⟩ := short
  constructor
  · intro x y e
    have a' : ¬ ∃ z, block z = block x ∧ G z x := by
      rintro ⟨z,_,g⟩
      have := s z x g; have := s x y e; have := b y; omega
    have b' : ¬ ∃ z, block y = block z ∧ G y z := by
      rintro ⟨z,_,g⟩
      have := s y z g; have := s x y e; have := b z; omega
    unfold assign
    rw [if_neg a',if_neg b']
    by_cases eq : block x = block y
    · rw [if_pos (show ∃ z, block x = block z ∧ G x z from ⟨y,eq,e⟩),
          if_pos (show ∃ z, block z = block y ∧ G z y from ⟨x,eq,e⟩)]
      exact pos
    · have := mono x y e; have := bd y
      split_ifs <;> omega
  · intro x; have := bd x; unfold assign; split_ifs <;> omega

#print axioms verifySharp
#print axioms peelRounds
#print axioms residual
end Peeling


-- On a complete middle rectangle delete exactly one link.
-- A changing answer requires an inversion unique to that link.
section Rectangle
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
def rect (A : X → V) (B : Y → V) (p : Query V) :=
  ∀ x y, p (A x) < p (B y)
def hole (A : X → V) (B : Y → V) (p : Query V) (z : X × Y) :=
  ∀ x y, (x,y) ≠ z → p (A x) < p (B y)
theorem quadratic (A : X → V) (B : Y → V) (p : I → Query V)
    (detect : ∀ z, ∃ i, hole A B (p i) z ∧ ¬rect A B (p i)) :
    Fintype.card X * Fintype.card Y ≤ Fintype.card I := by
  let f := fun z => (detect z).choose
  have inj : Function.Injective f := by
    intro z u eq
    obtain ⟨g,no⟩ := (show hole A B (p (f z)) z ∧ ¬rect A B (p (f z)) from (detect z).choose_spec)
    have h : hole A B (p (f u)) u := (detect u).choose_spec.1
    rw [← eq] at h
    by_contra ne
    apply no
    intro x y
    by_cases e : (x,y) = z
    · exact h x y (e ▸ ne)
    · exact g x y e
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_injective f inj
#print axioms quadratic
end Rectangle

-- The complete list of missing prerequisites on putting a job first
-- identifies its column, including the empty column on success.
def missing (G : Graph V) (x : V) (S : V → Prop) := fun y => G y x ∧ ¬S y
theorem missingColumns (G : Graph V) :
    (fun y x => missing G x (fun _ => False) y) = G := by
  funext y x
  simp [missing]
#print axioms missingColumns
end
end Plan

namespace Plan
open Classical Finset
noncomputable section

-- Section 10. A segment word is read along a path of the enlarged
-- interval DAG. The two incident segments must jointly fit.
def Word (s d : ℕ) (v : List ℕ) : Prop :=
  (∀ x ∈ v, x ≤ d) ∧
  v.IsChain (fun x y => x+y ≤ s)

theorem pairBound {s d : ℕ} {v : List ℕ} (h : Word s d v) :
    v.sum ≤ (v.length/2)*min (2*d) s + (v.length%2)*d := by
  induction v using List.twoStepInduction with
  | nil => simp
  | singleton a => have := h.1 a (by simp); simpa using this
  | cons_cons a b xs ih =>
    have ab := h.1 a (by simp)
    have bb := h.1 b (by simp)
    have adj := h.2
    simp only [List.isChain_cons_cons] at adj
    have tail : xs.IsChain (fun x y => x+y ≤ s) := by
      cases xs with
      | nil => simp
      | cons c ys => exact (List.isChain_cons_cons.mp adj.2).2
    have aux : Word s d xs := ⟨fun x e => h.1 x (by simp [e]),tail⟩
    have hh := ih aux
    have p : a+b ≤ min (2*d) s := by omega
    simp only [List.length_cons,List.sum_cons]
    rw [show xs.length+1+1=xs.length+2 by omega,Nat.add_div_right _ (by decide : 0 < 2),
      Nat.succ_mul, Nat.add_mod_right]
    omega

-- Cut a path at any edge. If the path so far has x vertices
-- in the earlier block and the suffix has y in the later block,
-- the local path lengths dominate both segments.
theorem contact (x y pre post s : ℕ) (l : x ≤ pre) (r : y ≤ post)
    (edge : pre+post ≤ s) : x+y ≤ s := by omega

-- Section 7. Per-tape counting after summing over words. There are
-- eight possible patterns. Any successful low plan fits at most one.
theorem lanesCount (N lost compat changes successes Q D : ℕ)
    (low : 3*lost ≤ N) (union : compat ≤ N + 8*lost)
    (cover : successes ≤ compat+changes) (high : 16*N ≤ 3*successes)
    (mass : changes*D ≤ 8*N*Q) (pos : 0 < N) :
    5*D ≤ 24*Q := by
  have e : 5*N ≤ 3*changes := by omega
  have p := Nat.mul_le_mul_right D e
  have z : N*(5*D) ≤ N*(24*Q) := by
    calc
      _ = 5*N*D := by ring
      _ ≤ 3*changes*D := p
      _ = 3*(changes*D) := by ring
      _ ≤ 3*(8*N*Q) := Nat.mul_le_mul_left 3 mass
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left z pos
#print axioms pairBound
#print axioms lanesCount
end
end Plan


namespace Plan
open Classical
-- If the earliest missing predecessor is returned, testing just before i
-- finds exactly the relation (i,j), regardless of other prerequisites.
def earliestName (G : Graph ℕ) (i j u : ℕ) :=
  G u j ∧ i ≤ u ∧ ∀ v, G v j → i ≤ v → u ≤ v
theorem readPair (G : Graph ℕ) (i j : ℕ) : earliestName G i j i ↔ G i j :=
  ⟨fun h => h.1,fun h => ⟨h,le_rfl,fun _ _ a => a⟩⟩

-- At the first forced conflict x,y take the gap after the last
-- unfinished earlier old block. If a later fresh predecessor is missing
-- the latest-name rule masks all old names. To distinguish, none may be.
def visible {m : ℕ} (f : Mask m) (p : Fin m → ℕ) (x y : ℕ) :=
  (∀ j, f j = false → p j < y → x < p j) ∧ (∀ j, f j = true → p j < y)
theorem namedForce {m : ℕ} (f g : Mask m) (p : Fin m → ℕ) (x y : ℕ)
    (bad : y ≤ x) (hf : visible f p x y) (hg : visible g p x y) : f = g := by
  funext j
  cases a : f j <;> cases b : g j
  · rfl
  · have := hf.1 j a (hg.2 j b); have := hg.2 j b; omega
  · have := hg.1 j b (hf.2 j a); have := hf.2 j a; omega
  · rfl

-- The last missing predecessor must itself be a generator.
theorem latestDirect (G : Graph ℕ) (ord : Safe G id) (p : Query ℕ) (x y : ℕ)
    (edge : Relation.TransGen G x y) (miss : p y ≤ p x)
    (before : ∀ z, p z < p y → ∀ u, Relation.TransGen G u z → p u < p z)
    (last : ∀ z, G z y → p y ≤ p z → z ≤ x) : G x y := by
  cases edge with
  | single e => exact e
  | @tail z _ path e =>
    have hu := (closureSafe G id).mpr ord _ _ path
    simp only [id] at hu
    by_cases hz : p z < p y
    · have := before z hz _ path; omega
    · have := last z e (by omega); omega
#print axioms readPair
#print axioms namedForce
#print axioms latestDirect
end Plan

namespace Plan
noncomputable section
open Classical

-- A learner may return arbitrary data, in particular just a plan.
def Learner (V R : Type) : ℕ → ℕ → Type
  | 0, _ => R
  | r+1, Q => Σ q : Fin (Q+1), (Fin q.val → Query V) ×
      ((Fin q.val → Reply) → Learner V R r (Q-q.val))
variable {V W R I : Type} {r Q m : ℕ}
def output : (r Q : ℕ) → Learner V R r Q → Oracle V → R
  | 0, _, A, _ => A
  | r+1, Q, A, o => output r (Q-A.1.val) (A.2.2 fun i => o (A.2.1 i)) o

def report (f : R → Bool) : (r Q : ℕ) → Learner V R r Q → Tree V r Q
  | 0, _, A => f A
  | r+1, Q, A => ⟨A.1,A.2.1,fun t => report f r (Q-A.1.val) (A.2.2 t)⟩

theorem reported (f : R → Bool) (r Q : ℕ) (A : Learner V R r Q) (o : Oracle V) :
    run r Q (report f r Q A) o = f (output r Q A o) := by
  induction r generalizing Q with
  | zero => rfl
  | succ r ih => simp only [run,output,report,ih]

variable [Fintype I] [Nonempty I] [Fintype W] [Nonempty W]
def Wins (G : W → Bool → Graph V) (good : W → Bool → R → Prop)
    (A : I → Learner V R r Q) :=
  ∀ w b, 2*Fintype.card I ≤ 3*∑ i, if good w b (output r Q (A i) (obs (G w b))) then 1 else 0

theorem reduction (G : W → Bool → Graph V)
    (hard : Hard (fun w b => obs (G w b)) r (2^m))
    (good : W → Bool → R → Prop)
    (sep : ∀ w u p, good w false p → good u true p → False)
    (A : I → Learner V R r Q) (ok : Wins G good A) : 2^m ≤ 3*Q := by
  let f := fun p => if ∃ w, good w false p then false else true
  have label (w b p) (h : good w b p) : f p = b := by
    cases b with
    | false => exact if_pos ⟨w,h⟩
    | true => exact if_neg (fun ⟨v,hv⟩ => sep v w p hv h)
  apply budget hard (fun i => report f r Q (A i))
  intro w b
  refine (ok w b).trans (Nat.mul_le_mul_left _ (sum_le _ _ ?_))
  intro i
  rw [reported]
  split
  next h => simp only [point,label w b _ h,if_true,le_refl]
  next => exact Nat.zero_le _

def LegalAt (G : Graph V) (L : ℕ) (p : Query V) := Safe G p ∧ ∀ i, p i < L
def Optimal (G : Graph V) (p : Query V) :=
    Safe G p ∧ ∀ L, Fits G L → ∀ i, p i < L

-- The learner is required to return only an optimal leveling.
theorem plansOnly (G : W → Bool → Graph V)
    (hard : Hard (fun w b => obs (G w b)) r (2^m))
    (lo : ∀ w, Fits (G w false) (2*r+1))
    (hi : ∀ w, ¬Fits (G w true) (2*r+1))
    (A : I → Learner V (Query V) r Q)
    (ok : Wins G (fun w b => Optimal (G w b)) A) : 2^m ≤ 3*Q :=
  reduction G hard _ (fun w u p l h => hi u ⟨p,h.1,l.2 _ (lo w)⟩) A ok

theorem incompatible (G : W → Bool → Graph V) (L : ℕ)
    (hard : Hard (fun w b => obs (G w b)) r (2^m))
    (no : ∀ w u, ¬Fits (fun x y => G w false x y ∨ G u true x y) L)
    (A : I → Learner V (Query V) r Q)
    (ok : Wins G (fun w b => LegalAt (G w b) L) A) : 2^m ≤ 3*Q := by
  refine reduction G hard _ ?_ A ok
  intro w u p l h
  exact no w u ⟨p,fun x y e => e.elim (l.1 x y) (h.1 x y),l.2⟩

-- End-to-end existential family and universal learner, with no graph
-- recovery or output of a path required by the success predicate.
theorem mainLower (r m : ℕ) :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (_ : Nonempty W)
      (G : W → Bool → Graph V),
      Fintype.card V = 2*r+2+(2^r-1)*m ∧
      (∃ p, ∀ w b, Safe (G w b) p) ∧
      (∀ w b, Fits (G w b) (2*r+2)) ∧
      ∀ (I : Type) [Fintype I] [Nonempty I] (Q : ℕ) (A : I → Learner V (Query V) r Q),
        Wins G (fun w b => Optimal (G w b)) A → 2^m ≤ 3*Q := by
  obtain ⟨V,W,fv,fw,nw,G,sz,ord,h,hi,hard⟩ := discoveryLower r 1 m
  refine ⟨V,W,fv,fw,nw,G,by simpa using sz,ord,?_,?_⟩
  · intro w b
    obtain ⟨p,s,u⟩ := h w b
    refine ⟨p,s,fun i => ?_⟩
    have := u i
    cases b <;> simp [offset] at this <;> omega
  · intro I fi ni Q A ok
    exact plansOnly G hard (fun w => h w false) hi A ok
#print axioms mainLower
#print axioms incompatible
end
end Plan
