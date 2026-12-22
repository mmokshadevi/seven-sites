from reportlab.pdfgen import canvas
from reportlab.lib.pagesizes import A4
from reportlab.lib import colors
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.enums import TA_CENTER
from pathlib import Path
import math,os,re,html,json
root = Path(__file__).resolve().parent.parent
file = Path(os.environ.get('SEVEN_PDF', root / 'Seven-sites.pdf'))
PAGES = 30
W,H=A4
L=51.5;body=W-2*L;R=W-L
C=colors.HexColor
ink=C('#182F35');soft=C('#465E61');sea=C('#00645C');red=C('#963F27')
light=C('#E6F3EE');warm=C('#F9EDE5');line=C('#CEDAD6');cream=C('#FAF9F4')
fonts={'B':'DejaVuSerif.ttf','Bd':'DejaVuSerif-Bold.ttf','Bi':'DejaVuSerif-Italic.ttf',
    'Bbi':'DejaVuSerif-BoldItalic.ttf','H':'DejaVuSerif.ttf','Hi':'DejaVuSerif-Italic.ttf',
    'S':'DejaVuSans.ttf','Sb':'DejaVuSans-Bold.ttf','M':'DejaVuSansMono.ttf'}
roots=[Path(x) for x in (os.environ.get('DEJAVU_DIR'), 'C:/Windows/Fonts',
       '/usr/share/fonts/truetype/dejavu','/usr/local/share/fonts','/Library/Fonts',
       Path.home() / 'Library/Fonts') if x]
for name,path in fonts.items():
    source=next((d/path for d in roots if (d/path).is_file()),None)
    if source is None:
        raise FileNotFoundError(f'Find {path} by setting DEJAVU_DIR to your DejaVu font directory.')
    pdfmetrics.registerFont(TTFont(name,str(source)))
pdfmetrics.registerFontFamily('B',normal='B',bold='Bd',italic='Bi',boldItalic='Bbi')
pdfmetrics.registerFontFamily('S',normal='S',bold='Sb',italic='S',boldItalic='Sb')
c=canvas.Canvas(str(file),pagesize=A4,pageCompression=1,invariant=1)
c.setTitle('Seven sites, twenty-two readings | Recovering a three-dimensional field')
c.setAuthor('Seven Sites contributors')
c.setSubject('Exact sampling, Fourier aliases and three-dimensional Hessian measurements')
def draw(x,y,s,font='S',size=10,col=ink,align='l'):
    s=str(s)
    missing={f for f in s if ord(f) not in pdfmetrics.getFont(font).face.charWidths}
    if missing:print('GLYPH',font,missing,s[:48])
    c.setFillColor(col);c.setFont(font,size)
    if align=='l':c.drawString(x,y,s)
    elif align=='c':c.drawCentredString(x,y,s)
    else:c.drawRightString(x,y,s)
def rule(x1,y1,x2,y2,col=line,width=.65,dash=None):
    c.saveState();c.setLineWidth(width);c.setStrokeColor(col)
    if dash:c.setDash(dash)
    c.line(x1,y1,x2,y2);c.restoreState()
def box(x,y,w,h,col,r=0):
    c.setFillColor(col);c.roundRect(x,y,w,h,r,fill=1,stroke=0)
def dot(x,y,r,col):
    c.setFillColor(col);c.circle(x,y,r,stroke=0,fill=1)
def rich(s):
    t=html.escape(s,quote=False)
    t=re.sub(r'\*\*(.*?)\*\*',r'<b>\1</b>',t);t=re.sub(r'\*(.*?)\*',r'<i>\1</i>',t)
    t=re.sub(r'_\{([^}]+)\}',r'<sub>\1</sub>',t)
    t=re.sub(r'\^\{([^}]+)\}',r'<super>\1</super>',t)
    t=t.replace(' |BR| ','<br/>')
    return t
def makep(s,font,size,lead,col,center=False):
    for char in set(s):
        if char in '{}^_*\n ' or ord(char) in pdfmetrics.getFont(font).face.charWidths:continue
        print('MISSING',font,char,s[:44])
    return Paragraph(rich(s),ParagraphStyle('basic',fontName=font,fontSize=size,leading=lead,textColor=col,
        alignment=TA_CENTER if center else 0,allowWidows=1,allowOrphans=1,splitLongWords=0,spaceBefore=0,spaceAfter=0))
class Page:
    def __init__(self,num,title,kicker,blurb=None,sz=28,brand='SPARSE CURVATURE',base=10.6,lead=15.25):
        self.n=num;self.base=base;self.lead=lead;self.y=H-79
        c.bookmarkPage('p'+str(num));c.addOutlineEntry(title,'p'+str(num),0)
        draw(L,H-35,'SEVEN SITES     /     SAMPLING THEORY', 'Sb',8.4,sea)
        draw(R,H-35,brand,'S',8.2,soft,'r')
        rule(L,H-47,R,H-47)
        draw(L,self.y,str(num).zfill(2)+'    /    '+kicker.upper(),'Sb',9,red)
        self.y-=38
        sz=min(sz,(body-2)/pdfmetrics.stringWidth(title,'H',1))
        if sz<20:print('Long title',num)
        draw(L,self.y,title,'H',sz)
        self.y-=14
        if blurb:self.p(blurb,font='S',size=11.15,lead=15.5,col=sea,gap=15)
    def p(self,s,gap=9,font='B',size=None,lead=None,col=ink,x=0,limit=None):
        p=makep(s,font,size or self.base,lead or self.lead,col)
        w,h=p.wrap(limit or body-x,600)
        self.y-=h;p.drawOn(c,L+x,self.y);self.y-=gap
    def h(self,s,top=4):
        self.y-=top+14;draw(L,self.y,s,'Sb',12.15,sea);self.y-=8
    def eq(self,s,size=12.4,gap=11,pad=8,fill=light,col=ink):
        p=makep(s,'B',size,size*1.52,col,True);w,h=p.wrap(body-16,160)
        if h>size*1.55*(1+s.count('|BR|')):print('eqwrap',self.n,s[:60])
        self.y-=h+2*pad
        box(L,self.y,body,h+2*pad,fill,5);p.drawOn(c,L+8,self.y+pad+.5);self.y-=gap
    def note(self,title,s,fill=warm,accent=red,gap=9):
        p=makep(s,'S',10,14.7,ink);_,h=p.wrap(body-32,250)
        high=h+40
        self.y-=high
        box(L,self.y,body,high,fill,4);box(L,self.y,2.4,high,accent)
        draw(L+15,self.y+high-19,title,'Sb',10,accent)
        p.drawOn(c,L+15,self.y+11);self.y-=gap
    def small(self,s,gap=10):self.p(s,gap,font='S',size=9.0,lead=13.1,col=soft)
    def table(self,labels,records,widths=None,fs=9.25,rh=22.5,high=(),gap=12,align=None):
        if widths is None:widths=[1/len(labels)]*len(labels)
        if align is None:align='l'+'r'*(len(labels)-1)
        assert abs(sum(widths)-1)<1.e-6
        xx=[L+body*sum(widths[:i]) for i in range(len(widths)+1)]
        for idx,row in enumerate([labels]+list(records)):
            yy=self.y-rh
            if idx==0:box(L,yy,body,rh,ink)
            elif idx in high:box(L,yy,body,rh,light)
            elif idx%2==0:box(L,yy,body,rh,cream)
            assert len(row)==len(labels)
            for i,cell in enumerate(row):
                style='Sb' if idx==0 or idx in high else 'S'
                fsz=fs-.48 if idx==0 else fs
                delta=xx[i+1]-xx[i]
                if pdfmetrics.stringWidth(str(cell),style,fsz)>delta-10:print('widecell',self.n,idx,i,cell,round(delta-10))
                x={'l':xx[i]+7,'r':xx[i+1]-7,'c':(xx[i]+xx[i+1])/2}[align[i]]
                draw(x,yy+(rh-fsz)/2+1.3,cell,style,fsz,colors.white if idx==0 else sea if idx in high else ink,align[i])
            self.y=yy
        rule(L,self.y,R,self.y)
        self.y-=gap
    def cite(self,label,s,url):
        self.y-=13
        draw(L,self.y,label,'Sb',9.65,sea)
        ww=pdfmetrics.stringWidth(label,'Sb',9.65)
        if ww>body:print('long cite',self.n,label)
        c.linkURL(url,(L,self.y-3,L+ww,self.y+11),relative=0,thickness=0)
        rule(L,self.y-2.6,L+ww,self.y-2.6,sea,.38)
        self.y-=7;self.p(s,font='S',size=9.35,lead=13.2,col=soft,gap=9)
    def end(self):
        if self.y<46:print('OVERFLOW',self.n,round(self.y,1))
        print('Page',self.n,'bottom',round(self.y,1))
        rule(L,40,R,40)
        draw(L,24,'Research note     /     22 December 2026     /     CC0 1.0','S',8.2,soft)
        draw(R,24,str(self.n).zfill(2)+'    /    '+str(PAGES),'Sb',8.45,sea,'r')
        c.showPage()
def chips(page,full=False):
    rad=19
    y=page.y-35
    for i in range(7):
        x=L+body*(i+.5)/7
        curves={0} if full else {1,4}
        grads={1,2,4} if full else {0}
        col=red if i in curves else sea if i in grads else line
        dot(x,y,rad,col)
        draw(x,y-4,i,'Sb',11.5,colors.white if i in curves|grads else ink,'c')
        draw(x,y-37,(('E + G + H' if full else 'E + G + M') if i in curves else 'E + G' if i in grads else 'E'),'Sb',8.8,col if col!=line else soft,'c')
    page.y-=94
def aliaspicture(page):
    y=page.y-60
    for i in range(2):
        x=L+(i+.5)*body/2
        rule(x-64,y,x+64,y,line);rule(x,y-46,x,y+46,line)
        if i==0:
            for a in [-36,36]:
                rule(x-36,y+a,x+36,y+a,soft,1)
                rule(x+a,y-36,x+a,y+36,soft,1)
            for a in [-36,36]:
                for b in [-36,36]:
                    sign=a*b>0
                    dot(x+a,y+b,10,sea if sign else red);draw(x+a,y+b-3.5,'+' if sign else '−','Sb',10,colors.white,'c')
            draw(x,y-64,'Four coefficients cancel','Sb',9,ink,'c')
        else:
            for a in [-36,36]:
                for b in [-36,36]:
                    dot(x+a,y+b,10,sea);draw(x+a,y+b-3.5,'+','Sb',10,colors.white,'c')
            draw(x,y-64,'The mixed derivative adds them','Sb',9,ink,'c')
    rule(L+body/2,y-64,L+body/2,y+48)
    page.y-=145
