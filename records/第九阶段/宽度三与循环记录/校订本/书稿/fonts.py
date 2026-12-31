"""把本机思源系可变字体做成 PDF 用的固定字重。原字体不随书分发。"""
from fontTools.ttLib import TTFont
from fontTools.varLib.instancer import instantiateVariableFont
from pathlib import Path
import os,sys
HERE=Path(__file__).resolve().parent
STAGE=Path(os.environ.get('AES_CACHE',HERE.parent/'tmp'/'pdfs'/'fonts'))
STAGE.mkdir(exist_ok=True,parents=True)
def faces(names=()):
    for family,weight,nick in [('Serif',440,'Text'),('Sans',520,'Sans'),('Sans',735,'Head')]:
        if names and nick not in names: continue
        path=STAGE/(nick+'.ttf')
        if path.is_file(): continue
        src=Path(os.environ.get('AES_FONTS','C:/Windows/Fonts'))/('Noto'+family+'SC-VF.ttf')
        f=TTFont(str(src),recalcTimestamp=False)
        print('Generating',nick,flush=True)
        instantiateVariableFont(f,{'wght':weight},inplace=True,overlap=False,optimize=False)
        name=f['name']
        for rec in name.names:
            if rec.nameID in (1,2,3,4,6,16,17):
                s='AES'+nick if rec.nameID not in (2,17) else 'Regular'
                rec.string=s.encode(rec.getEncoding())
        f.save(str(path))
        print(path.name,path.stat().st_size,flush=True)
if __name__=='__main__': faces(sys.argv[1:])
