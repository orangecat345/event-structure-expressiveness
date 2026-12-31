"""请用 Python 3.10 或以上运行。只读课文，重建同目录上一级的 output/。"""
from catalog import *
import argparse,sys

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only',choices=('html','pdf','all'),default='all')
    args=parser.parse_args()
    if args.only!='pdf':
        from reader import generate
        generate()
    if args.only!='html':
        folder=Path(os.environ.get('AES_CACHE',TMP/'fonts'))
        if not all((folder/(nick+'.ttf')).is_file() for nick in ('Text','Sans','Head')):
            from fonts import faces
            faces()
        import typeset,workbook
        typeset.make();workbook.workbook();typeset.stats()
        if typeset.ISSUES or typeset.MISSING:raise RuntimeError('排版未通过，请查 tmp/pdfs/layout.json。')
        from check_text import compare
        compare()
    print('书稿生成完成。')
if __name__=='__main__':main()
