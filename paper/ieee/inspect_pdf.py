"""Optional checks on the released two-column PDFs. Requires PyMuPDF."""
import fitz
from build import HERE, ROOT, TITLES

PAGES={'main':5,'memory':2,'records':6,'spectrum':7,'contexts':7,'surplus':10,'wires':10,'attainment':9}
WIDE={('wires',10)}
LICENSE=''.join((ROOT/'LICENSE').read_text(encoding='utf8').split())


def check(name):
    with fitz.open(HERE/(name+'.pdf')) as doc:
        assert doc.metadata['title'].strip()==TITLES[name]
        assert doc.metadata['author']=='Y.jinyu'
        assert doc.metadata['subject']=='LZU Async lab'
        first=doc[0].get_text()
        assert 'Y.jinyu\nLZU Async lab' in first and 'Anonymous Author' not in first
        assert len(doc)==PAGES[name]+1
        assert ''.join(doc[-1].get_text().split())==LICENSE
        fonts={a[0] for p in doc for a in p.get_fonts()}
        assert fonts and all(doc.extract_font(font)[3] for font in fonts)
        for p in doc:
            assert (p.rect.width,p.rect.height)==(612,792)
            if p.number+1==len(doc):continue
            assert p.get_text().strip()
            for x0,y0,x1,y1,t,*_ in p.get_text('words'):
                where=(name,p.number+1,t,x0,y0,x1,y1)
                assert x0>=40 and x1<=572 and y0>=35 and y1<=763,where
                if p.number and (name,p.number+1) not in WIDE:
                    assert not(x0<304 and x1>308 and len(t)>=2),where
        print(name,len(doc)-1,'paper pages plus license,',len(fonts),'embedded fonts')


if __name__=='__main__':
    assert set(PAGES)==set(TITLES)
    for stem in TITLES:check(stem)
