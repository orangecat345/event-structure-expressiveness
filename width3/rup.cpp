// Text LRAT checker for the RUP-only fragment used here. No solver headers.
// Input: the generated DIMACS file as argv[1], the untrusted proof on stdin.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <climits>
#include <vector>
#include <string>
#include <algorithm>
#include <unordered_map>

using namespace std;

[[noreturn]] static void reject(const char *why) {
    fprintf(stderr, "RUP rejected: %s\n", why);
    exit(1);
}

struct Reader {
    FILE *src;
    char buf[1<<15];
    int pos=0, size=0, ch=' ';
    explicit Reader(FILE *f): src(f) {}
    void advance() {
        if (pos==size) {
            size=int(fread(buf,1,sizeof(buf),src));
            pos=0;
        }
        ch=size ? static_cast<unsigned char>(buf[pos++]) : EOF;
    }
    int peek() {
        while (ch==' ' || ch=='\n' || ch=='\r' || ch=='\t') advance();
        return ch;
    }
    void expect(const char *s) {
        peek();
        for (;*s;++s) {
            if (ch!=*s) reject("unexpected token");
            advance();
        }
        sep();
    }
    void sep() {
        if (ch!=EOF && ch!=' ' && ch!='\n' && ch!='\r' && ch!='\t')
            reject("missing separator");
    }
    int number() {
        bool neg=(peek()=='-');
        if (neg) advance();
        if (ch<'0' || ch>'9') reject("integer required");
        int n=0;
        do {
            if (n>(INT_MAX-(ch-'0'))/10) reject("integer overflow");
            n=n*10+ch-'0';
            advance();
        } while (ch>='0' && ch<='9');
        sep();
        return neg ? -n : n;
    }
};

int main(int argc, char **argv) {
    if (argc!=2) reject("expected DIMACS filename");
    FILE *file=fopen(argv[1],"rb");
    if (!file) reject("cannot open DIMACS");
    Reader input(file), proof(stdin);
    input.expect("p"); input.expect("cnf");
    int vars=input.number(), initial=input.number();
    if (vars<=0 || vars>INT_MAX/2-1 || initial<=0 || initial==INT_MAX)
        reject("invalid header");
    // Use the low bit for polarity. A mark at l means l is false.
    auto lit=[&](int x) {
        if (abs(x)>vars) reject("literal out of bounds");
        return 2*abs(x)+(x<0);
    };
    unordered_map<int,vector<int>> db;
    db.reserve(initial+65536);
    for (int id=1;id<=initial;id++) {
        auto &clause=db[id];
        while (int x=input.number()) clause.push_back(lit(x));
    }
    if (input.peek()!=EOF || ferror(file)) reject("invalid DIMACS end");
    fclose(file);

    vector<int> mark(2*(vars+1),0);
    int last=initial, added=0;
    long long hints=0;
    bool empty=false;
    while (proof.peek()!=EOF) {
        if (proof.ch=='s') {
            proof.expect("s"); proof.expect("UNSATISFIABLE");
            if (proof.peek()!=EOF) reject("trailing input");
            break;
        }
        int id=proof.number();
        if (proof.peek()=='d') {
            proof.expect("d");
            while (int old=proof.number()) db.erase(old);
            continue;
        }
        if (id<=last) reject("non-increasing addition id");
        last=id;
        ++added;
        auto &goal=db[id];
        while (int x=proof.number()) {
            int a=lit(x);
            mark[a]=id;
            goal.push_back(a);
        }
        bool conflict=false;
        while (int hint=proof.number()) {
            ++hints;
            if (hint<=0 || hint>=id) reject("non-RUP or circular hint");
            auto it=db.find(hint);
            if (it==db.end()) reject("missing clause");
            if (conflict) reject("hint after conflict");
            int unit=0;
            for (int a:it->second) {
                if (mark[a]==id) continue;
                if (unit) reject("hint is not unit");
                unit=a;
            }
            if (unit) mark[unit^1]=id;
            else conflict=true;
        }
        if (!conflict) reject("no contradiction");
        if (goal.empty()) empty=true;
    }
    if (ferror(stdin) || !empty) reject("missing empty clause or read error");
    printf("VERIFIED initial=%d added=%d hints=%lld empty=1\n",initial,added,hints);
}
