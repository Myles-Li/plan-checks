"""Render the English source without network access or system font paths."""
import html,re,os
os.environ['SOURCE_DATE_EPOCH']='1797782400'
from pathlib import Path
from matplotlib import get_data_path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph

src = Path(__file__).with_name('paper.txt')
fonts = Path(get_data_path())/'fonts'/'ttf'
for short,f in [('Body','DejaVuSerif'),('Bold','DejaVuSerif-Bold'),('UI','DejaVuSans'),('Strong','DejaVuSans-Bold')]:
    pdfmetrics.registerFont(TTFont(short,str(fonts/(f+'.ttf'))))
pdfmetrics.registerFontFamily('Body',normal='Body',bold='Bold')
W,H = 612,810
L,R = 55,W-55
ink,navy,teal,muted,pale = map(colors.HexColor,['#192535','#112E49','#006B68','#50657A','#EDF5F5'])
c = Canvas(str(src.with_suffix('.pdf')),pagesize=(W,H),invariant=1)
c.setAuthor('')
c.setTitle('Learning shortest parallel plans from batched serial trials')
c.setSubject('Query complexity of hidden precedence constraints')
c.setCreator('Plan Checks 1.0')

def text(x,y,s,font='UI',size=9,color=ink,align='left'):
    c.setFont(font,size)
    c.setFillColor(color)
    {'left':c.drawString,'right':c.drawRightString,'center':c.drawCentredString}[align](x,y,s)


def rule(y):
    c.setLineWidth(.6)
    c.setStrokeColor(colors.HexColor('#B9CBD3'))
    c.line(L,y,R,y)


def format_text(s):
    s = html.escape(s,quote=False)
    s = re.sub(r'\^\{([^}]+)\}',r'<super>\1</super>',s)
    s = re.sub(r'_\{([^}]+)\}',r'<sub>\1</sub>',s)
    s = re.sub(r'\*\*([^*]+)\*\*',r'<b>\1</b>',s)
    s = re.sub(r'\[([^]]+)\]\((https?://[^)]+)\)',r'<link href="\2" color="#006B68">\1</link>',s)
    return s


def render(lines,scale,draw):
    y = H-63
    table = False
    for line in lines:
        if not line.strip():
            continue
        if line.startswith('|'):
            fields = line[1:].strip().split('|')
            widths = [0]+[.35+.65*i/(len(fields)-1) for i in range(1,len(fields))]
            h = 18*scale
            if draw:
                c.setFillColor(navy if not table else pale)
                c.rect(L,y-h,R-L,h,fill=True,stroke=False)
                for i,item in enumerate(fields):
                    f = 'UI' if table else 'Strong'
                    x = L+8 if i==0 else L+widths[i]*(R-L)-8
                    size = 9.1*scale
                    if i>0:
                        assert pdfmetrics.stringWidth(item,f,size)<.65*(R-L)/(len(fields)-1)-2,item
                    text(x,y-h*.71,item,f,size,ink if table else colors.white,'right' if i else 'left')
            y -= h+1
            table = True
            continue
        if table:
            y -= 10
        table = False
        font,size,lead,gap,color,align = 'Body',10.8,15.7,8,ink,0
        if line.startswith('# '):
            line = line[2:]
            font,size,lead,gap,color = 'Strong',20.5,24.8,15,navy
        elif line.startswith('## '):
            line = line[3:]
            y -= 4
            font,size,lead,gap,color = 'Strong',12,16,5,teal
        elif line.startswith('= '):
            line = line[2:]
            font,size,lead,gap,color,align = 'UI',11.3,17,9,navy,1
        elif line.startswith('~ '):
            line = line[2:]
            font,size,lead,gap,color = 'UI',9.4,13.7,8,muted
        st = ParagraphStyle('p',fontName=font,fontSize=size*scale,leading=lead*scale,
                            textColor=color,alignment=align,splitLongWords=0)
        para = Paragraph(format_text(line),st)
        w,h = para.wrap(R-L,900)
        y -= h
        if draw:
            para.drawOn(c,L,y)
        y -= gap*scale
    return y


pages = src.read_text(encoding='utf8').strip().split('@@ ')[1:]
for num,page in enumerate(pages,1):
    section,*lines = page.strip().splitlines()
    scale = 1.04
    while render(lines,scale,False)<46 and scale>.84:
        scale -= .005
    c.bookmarkPage('p'+str(num))
    c.addOutlineEntry(section,'p'+str(num))
    text(L,H-33,'PLAN CHECKS    /    '+section.upper(),'Strong',8.5,teal)
    text(R,H-33,'RESEARCH PAPER     1.0','UI',8.5,muted,'right')
    rule(H-43)
    y = render(lines,scale,True)
    print(num,round(scale,3),round(y,1),section)
    assert y>=45
    rule(40)
    text(L,24,'Learning shortest parallel plans from batched serial trials','UI',8.2,muted)
    text(R,24,f'{num:02d}   /   {len(pages):02d}','Strong',8.2,teal,'right')
    c.showPage()
c.save()
