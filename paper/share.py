"""Render the seven-label diagram in the README. Requires ReportLab and pdftoppm."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

here = Path(__file__).resolve().parent
roots = [Path(p) for p in (os.getenv('DEJAVU_DIR'), 'C:/Windows/Fonts',
         '/usr/share/fonts/truetype/dejavu', '/usr/local/share/fonts',
         '/Library/Fonts', Path.home() / 'Library/Fonts') if p]
for name, font in [('body','DejaVuSans'),('bold','DejaVuSans-Bold'),('title','DejaVuSerif')]:
    source = next(d / (font+'.ttf') for d in roots if (d / (font+'.ttf')).exists())
    pdfmetrics.registerFont(TTFont(name, str(source)))

paper, ink, muted = '#FAF9F4', '#163238', '#415B60'
teal, rust, light = '#03655F', '#A04127', '#D6E4DF'

def diagram(filename):
    c = canvas.Canvas(str(filename),pagesize=(1600,900),pageCompression=1,invariant=1)
    def text(x,y,s,face='body',size=26,tone=ink,align='l'):
        c.setFont(face,size)
        c.setFillColor(HexColor(tone))
        width = pdfmetrics.stringWidth(s,face,size)
        left = x if align=='l' else x-width if align=='r' else x-width/2
        assert left>=40 and left+width<=1560, (s,left,width)
        c.drawString(left,900-y,s)
    def line(x,y,r,z,t=light,w=2):
        c.setLineWidth(w)
        c.setStrokeColor(HexColor(t))
        c.line(x,900-y,r,900-z)
    def disk(x,y,r,t):
        c.setFillColor(HexColor(t))
        c.circle(x,900-y,r,stroke=0,fill=1)
    c.setFillColor(HexColor(paper))
    c.rect(0,0,1600,900,stroke=0,fill=1)
    text(70,72,'SEVEN SITES     /     SAMPLING THEORY','bold',22,teal)
    text(1530,72,'github.com/mmokshadevi/seven-sites','body',22,muted,'r')
    line(70,99,1530,99)
    text(70,190,'Seven sites, twenty-two readings','title',71)
    text(70,249,'Label each grid point by the remainder of x + y + z divided by seven.','body',31,muted)
    text(70,326,'A slice of the grid','bold',28,ink)
    text(498,326,'z = 0','body',24,muted,'r')
    for x in range(7):
        for y in range(7):
            r=(x+y)%7
            t=rust if r in (1,4) else teal if r==0 else light
            X,Y=98+x*62,739-y*62
            disk(X,Y,25,t)
            text(X,Y+9,str(r),'bold',24,ink if t==light else '#FFFFFF','c')
    line(564,301,564,765)
    text(628,326,'Readings at each label','bold',28,ink)
    x0=966
    for i in range(7):
        x=x0+i*86
        t=rust if i in (1,4) else teal if i==0 else muted
        text(x,395,str(i),'bold',27,t,'c')
    text(628,395,'Label','bold',22,muted)
    for k,(label,mark,sub) in enumerate([('Height',1,'everywhere'),('Slope',3,'x, y, z'),('Mixed curvature',3,'xy, xz, yz')]):
        y=421+k*87
        line(628,y,1527,y)
        text(628,y+35,label,'bold',25,ink)
        text(628,y+65,sub,'body',21,muted)
        for i in range(7):
            x=x0+i*86
            on=k==0 or i in (1,4) or k==1 and i==0
            if on:
                for j in range(mark):
                    disk(x+(j-(mark-1)/2)*18,y+44,7.6,[muted,teal,rust][k])
            else:
                line(x-7,y+44,x+7,y+44,'#A7BDB7',3)
    line(628,682,1527,682)
    text(628,748,'7 heights + 9 slopes + 6 mixed entries','bold',28,teal)
    text(1528,749,'= 22','title',48,ink,'r')
    line(70,804,1530,804)
    text(70,858,'Exact recovery for finite sums of waves with frequency length below √3/2 cycles per grid step.','body',26,ink)
    c.showPage()
    c.save()

if __name__ == '__main__':
    dest = here.parent/'Seven-sites'
    with TemporaryDirectory() as t:
        page = Path(t)/'diagram.pdf'
        diagram(page)
        subprocess.run(['pdftoppm','-png','-r','72','-singlefile',str(page),str(dest)],check=True)
