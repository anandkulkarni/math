"""Render two exact Hasse diagrams with ReportLab. Measurements in points."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor,white
ink=HexColor('#122F48')
sea=HexColor('#007970')
amber=HexColor('#B35724')
grey=HexColor('#7493A4')
def make(cyclic):
    h=115
    f=Canvas('cycle.pdf' if cyclic else 'trim.pdf',pagesize=(472,h),invariant=True)
    n=8 if cyclic else 6
    step=(472-48)/n
    p={}
    for i in range(n+1): p['b',i+1]=(24+step*i,h/2)
    for i in range(1,n+1):
        for name,offset in [('a',-32),('c',32)]:
            if not cyclic and (name,i) in [('a',4),('c',3)]: continue
            x,y=24+(i-.5)*step,h/2+offset
            p[name,i]=(x,y)
            for j in [i,i+1]:
                f.setLineWidth(1.05)
                f.setStrokeColor(amber if not cyclic and (name,i) in [('a',3),('c',4)] else grey)
                f.line(x,y,*p['b',j])
    for (name,i),(x,y) in p.items():
        oncut=cyclic and name=='b' and i in [1,9]
        bridge=not cyclic and (name,i) in [('a',3),('c',4),('b',4)]
        col=amber if bridge or oncut else ink if name=='b' else sea
        f.setLineWidth(1.2)
        f.setFillColor(col)
        f.setStrokeColor(col)
        f.circle(x,y,3.15,fill=1,stroke=1)
        if oncut: f.circle(x,y,6.0,fill=0,stroke=1)
        xx,yy=x-4,y+(8 if name=='c' else -16 if name=='a' else 8)
        if name=='b' and i==1: xx,yy=x-18,y-3
        if name=='b' and i==n+1:xx,yy=x+9,y-3
        f.setFont('Times-Italic',12)
        f.drawString(xx,yy,name)
        f.setFont('Times-Roman',8)
        f.drawString(xx+5.8,yy-2.3,str(i if i!=9 else 1))
    f.showPage()
    f.save()
make(True)
make(False)
