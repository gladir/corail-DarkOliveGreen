(* GWBASIC - Interpréteur GW-BASIC en mode texte.
   @author: Sylvain Maltais (support@gladir.com)
   @website(https://www.gladir.com/corail-darkolivegreen)
   @abstract(Target: OBERONC (OS2-0))
   Clone de GWBASIC.PAS du projet Corail. *)
MODULE gwbasic;

IMPORT In, Out, Files, MathL, Args;

CONST
  MaxStr = 256;
  MaxLine = 2000;
  MaxSym = 1000;
  MaxCell = 20000;
  MaxDim = 8;
  MaxFor = 32;
  MaxGosub = 100;
  MaxWhile = 32;
  MaxFile = 8;
  MaxFn = 64;

TYPE
  String = ARRAY MaxStr OF CHAR;
  Name = ARRAY 42 OF CHAR;
  Value = RECORD isStr, dbl: BOOLEAN; n: LONGREAL; s: String END;
  StrPtr = POINTER TO StrRec;
  StrRec = RECORD s: String END;
  Cell = RECORD n: LONGREAL; p: StrPtr END;
  Symbol = RECORD
    name: Name;
    isArr: BOOLEAN;
    base, size, ndim: INTEGER;
    dim: ARRAY MaxDim OF INTEGER
  END;
  LinePtr = POINTER TO LineRec;
  LineRec = RECORD num: INTEGER; text: String END;
  ForRec = RECORD cell, line, pos: INTEGER; limit, step: LONGREAL END;
  GosubRec = RECORD line, pos, fsp, wsp: INTEGER END;
  LoopRec = RECORD line, pos: INTEGER END;
  FileRec = RECORD mode: CHAR; f: Files.File; r: Files.Rider; col: INTEGER END;
  FnRec = RECORD name: Name; line, pos: INTEGER END;
  EvalProc = PROCEDURE (VAR v: Value);

VAR
  lines: ARRAY MaxLine OF LinePtr;
  nLines: INTEGER;
  buf, direct: String;      (* ligne en cours d'exécution, ligne directe *)
  cur, pos: INTEGER;        (* cur = -1 en mode direct *)
  stmtLine, stmtPos: INTEGER;
  syms: ARRAY MaxSym OF Symbol;
  nSyms: INTEGER;
  cells: ARRAY MaxCell OF Cell;
  nCells: INTEGER;
  fors: ARRAY MaxFor OF ForRec;
  gosubs: ARRAY MaxGosub OF GosubRec;
  whiles: ARRAY MaxWhile OF LoopRec;
  fsp, gsp, wsp: INTEGER;
  files: ARRAY MaxFile + 1 OF FileRec;
  fns: ARRAY MaxFn OF FnRec;
  nFns, fnDepth: INTEGER;
  defType: ARRAY 26 OF CHAR;
  optBase: INTEGER;
  err, errNum, errLine: INTEGER;
  onErr, resLine, resPos: INTEGER;
  inHandler: BOOLEAN;
  contLine, contPos: INTEGER;
  dataLine, dataPos: INTEGER;
  inData: BOOLEAN;
  running, quit, trace, freshStmt: BOOLEAN;
  column, traced: INTEGER;
  seed: LONGREAL;
  evalExpr: EvalProc;

(* ------------------------------ Chaînes ------------------------------ *)

PROCEDURE SLen(s: ARRAY OF CHAR): INTEGER;
VAR i: INTEGER;
BEGIN
  i := 0;
  WHILE (i < LEN(s)) & (s[i] # 0X) DO INC(i) END
  RETURN i
END SLen;

PROCEDURE Copy(src: ARRAY OF CHAR; VAR dst: ARRAY OF CHAR);
VAR i: INTEGER;
BEGIN
  i := 0;
  WHILE (i < LEN(src)) & (i < LEN(dst) - 1) & (src[i] # 0X) DO dst[i] := src[i]; INC(i) END;
  dst[i] := 0X
END Copy;

PROCEDURE AddChar(VAR s: ARRAY OF CHAR; c: CHAR);
VAR n: INTEGER;
BEGIN
  n := SLen(s);
  IF n < LEN(s) - 1 THEN s[n] := c; s[n + 1] := 0X END
END AddChar;

PROCEDURE Append(VAR s: ARRAY OF CHAR; t: ARRAY OF CHAR);
VAR i, n: INTEGER;
BEGIN
  n := SLen(s); i := 0;
  WHILE (i < LEN(t)) & (t[i] # 0X) & (n < LEN(s) - 1) DO s[n] := t[i]; INC(n); INC(i) END;
  s[n] := 0X
END Append;

(* Extrait count caractères de s à partir de start (base 0). *)
PROCEDURE Sub(s: ARRAY OF CHAR; start, count: INTEGER; VAR d: ARRAY OF CHAR);
VAR i, n: INTEGER;
BEGIN
  n := SLen(s); i := 0;
  WHILE (i < count) & (start + i < n) & (i < LEN(d) - 1) DO d[i] := s[start + i]; INC(i) END;
  d[i] := 0X
END Sub;

PROCEDURE Upper(c: CHAR): CHAR;
BEGIN
  IF (c >= "a") & (c <= "z") THEN c := CHR(ORD(c) - 32) END
  RETURN c
END Upper;

PROCEDURE IsLetter(c: CHAR): BOOLEAN;
BEGIN
  RETURN (Upper(c) >= "A") & (Upper(c) <= "Z")
END IsLetter;

PROCEDURE IsDigit(c: CHAR): BOOLEAN;
BEGIN
  RETURN (c >= "0") & (c <= "9")
END IsDigit;

(* ------------------------------ Nombres ------------------------------ *)

PROCEDURE Int(x: LONGREAL): LONGREAL;
VAR q, r: INTEGER;
BEGIN
  IF ABS(x) < 1.0E9 THEN x := FLT(FLOOR(x))
  ELSIF ABS(x) < 1.0E14 THEN
    q := FLOOR(x / 65536.0);
    r := FLOOR(x - FLT(q) * 65536.0);
    x := FLT(q) * 65536.0 + FLT(r)
  END
  RETURN x
END Int;

PROCEDURE IntStr(k: INTEGER; VAR s: ARRAY OF CHAR);
VAR d: ARRAY 16 OF CHAR; n, i: INTEGER; neg: BOOLEAN;
BEGIN
  neg := k < 0; k := ABS(k); n := 0;
  REPEAT d[n] := CHR(ORD("0") + k MOD 10); k := k DIV 10; INC(n) UNTIL k = 0;
  i := 0;
  IF neg THEN s[0] := "-"; i := 1 END;
  WHILE n > 0 DO DEC(n); s[i] := d[n]; INC(i) END;
  s[i] := 0X
END IntStr;

(* Format d'affichage de GW-BASIC, sans le blanc de tête des positifs. *)
PROCEDURE NumStr(x: LONGREAL; dbl: BOOLEAN; VAR s: ARRAY OF CHAR);
VAR
  d: ARRAY 20 OF CHAR;
  num: ARRAY 16 OF CHAR;
  prec, e, i, k, n: INTEGER;
  m, half: LONGREAL;
  sci: BOOLEAN;
BEGIN
  s[0] := 0X;
  IF x = 0.0 THEN AddChar(s, "0")
  ELSE
    IF x < 0.0 THEN AddChar(s, "-"); x := -x END;
    IF dbl THEN prec := 16 ELSE prec := 7 END;
    e := 0; m := x;
    WHILE (m >= 10.0) & (e < 310) DO m := m / 10.0; INC(e) END;
    WHILE (m < 1.0) & (e > -330) DO m := m * 10.0; DEC(e) END;
    half := 0.5;
    FOR i := 2 TO prec DO half := half / 10.0 END;
    m := m + half;
    IF m >= 10.0 THEN m := m / 10.0; INC(e) END;
    FOR i := 0 TO prec - 1 DO
      k := FLOOR(m);
      IF k > 9 THEN k := 9 ELSIF k < 0 THEN k := 0 END;
      d[i] := CHR(ORD("0") + k);
      m := (m - FLT(k)) * 10.0
    END;
    n := prec;
    WHILE (n > 1) & (d[n - 1] = "0") DO DEC(n) END;
    sci := (e >= prec) OR (e < 0) & (n - e - 1 > prec);
    IF sci THEN
      AddChar(s, d[0]);
      IF n > 1 THEN
        AddChar(s, ".");
        FOR i := 1 TO n - 1 DO AddChar(s, d[i]) END
      END;
      IF dbl THEN AddChar(s, "D") ELSE AddChar(s, "E") END;
      IF e < 0 THEN AddChar(s, "-") ELSE AddChar(s, "+") END;
      IF ABS(e) < 10 THEN AddChar(s, "0") END;
      IntStr(ABS(e), num); Append(s, num)
    ELSIF e < 0 THEN
      AddChar(s, ".");
      FOR i := 2 TO -e DO AddChar(s, "0") END;
      FOR i := 0 TO n - 1 DO AddChar(s, d[i]) END
    ELSE
      FOR i := 0 TO e DO
        IF i < n THEN AddChar(s, d[i]) ELSE AddChar(s, "0") END
      END;
      IF n > e + 1 THEN
        AddChar(s, ".");
        FOR i := e + 1 TO n - 1 DO AddChar(s, d[i]) END
      END
    END
  END
END NumStr;

PROCEDURE DigitVal(c: CHAR): INTEGER;
VAR v: INTEGER;
BEGIN
  c := Upper(c);
  IF IsDigit(c) THEN v := ORD(c) - ORD("0")
  ELSIF (c >= "A") & (c <= "F") THEN v := ORD(c) - ORD("A") + 10
  ELSE v := 99
  END
  RETURN v
END DigitVal;

(* Lit un nombre dans s à partir de i. *)
PROCEDURE ScanNum(s: ARRAY OF CHAR; VAR i: INTEGER; VAR x: LONGREAL; VAR dbl: BOOLEAN): BOOLEAN;
VAR
  found, eneg: BOOLEAN;
  base, e, digits, k: INTEGER;
  scale: LONGREAL;
BEGIN
  x := 0.0; found := FALSE; dbl := FALSE; digits := 0;
  IF s[i] = "&" THEN
    INC(i); base := 8;
    IF Upper(s[i]) = "H" THEN base := 16; INC(i)
    ELSIF Upper(s[i]) = "O" THEN INC(i)
    END;
    WHILE DigitVal(s[i]) < base DO
      IF x < 1.0E12 THEN x := x * FLT(base) + FLT(DigitVal(s[i])) END;
      INC(i); found := TRUE
    END;
    IF (x > 32767.0) & (x <= 65535.0) THEN x := x - 65536.0 END
  ELSE
    WHILE IsDigit(s[i]) DO
      x := x * 10.0 + FLT(DigitVal(s[i])); INC(i); INC(digits); found := TRUE
    END;
    IF s[i] = "." THEN
      INC(i); scale := 1.0;
      WHILE IsDigit(s[i]) DO
        scale := scale * 10.0;
        x := x + FLT(DigitVal(s[i])) / scale;
        INC(i); INC(digits); found := TRUE
      END
    END;
    IF found & ((Upper(s[i]) = "E") OR (Upper(s[i]) = "D")) &
       (IsDigit(s[i + 1]) OR (s[i + 1] = "+") OR (s[i + 1] = "-")) THEN
      IF Upper(s[i]) = "D" THEN dbl := TRUE END;
      INC(i); eneg := s[i] = "-";
      IF (s[i] = "+") OR (s[i] = "-") THEN INC(i) END;
      e := 0;
      WHILE IsDigit(s[i]) DO
        IF e < 400 THEN e := e * 10 + DigitVal(s[i]) END;
        INC(i)
      END;
      IF e > 308 THEN e := 308 END;
      FOR k := 1 TO e DO
        IF eneg THEN x := x / 10.0 ELSE x := x * 10.0 END
      END
    END;
    IF digits > 7 THEN dbl := TRUE END;
    IF s[i] = "#" THEN dbl := TRUE; INC(i)
    ELSIF (s[i] = "!") OR (s[i] = "%") THEN INC(i)
    END
  END
  RETURN found
END ScanNum;

(* ------------------------------ Console ------------------------------ *)

PROCEDURE PutC(c: CHAR);
BEGIN
  Out.Char(c);
  IF c = 0AX THEN column := 0
  ELSIF (ORD(c) >= 32) & ((ORD(c) < 128) OR (ORD(c) >= 192)) THEN INC(column)
  END
END PutC;

PROCEDURE Print(s: ARRAY OF CHAR);
VAR i: INTEGER;
BEGIN
  i := 0;
  WHILE (i < LEN(s)) & (s[i] # 0X) DO PutC(s[i]); INC(i) END
END Print;

PROCEDURE NewLine;
BEGIN
  Out.Ln; column := 0
END NewLine;

PROCEDURE PrintLn(s: ARRAY OF CHAR);
BEGIN
  Print(s); NewLine
END PrintLn;

PROCEDURE PrintInt(k: INTEGER);
VAR s: ARRAY 16 OF CHAR;
BEGIN
  IntStr(k, s); Print(s)
END PrintInt;

PROCEDURE Ansi(a, b: INTEGER; cmd: CHAR);
BEGIN
  Out.Char(1BX); Out.Char("[");
  PrintInt(a);
  IF b >= 0 THEN Print(";"); PrintInt(b) END;
  Out.Char(cmd)
END Ansi;

(* Lit une ligne au clavier. La fin de l'entrée termine l'interpréteur. *)
PROCEDURE ReadLine(VAR s: String);
BEGIN
  In.Line(s); column := 0;
  IF ~In.Done & (s[0] = 0X) THEN quit := TRUE; running := FALSE END
END ReadLine;

(* ------------------------------ Erreurs ------------------------------ *)

(* Place pos en fin de ligne : toute analyse en cours s'arrête d'elle-même. *)
PROCEDURE Error(n: INTEGER);
BEGIN
  IF err = 0 THEN err := n END;
  pos := SLen(buf)
END Error;

PROCEDURE SyntaxError;
BEGIN
  Error(2)
END SyntaxError;

PROCEDURE ErrText(n: INTEGER; VAR s: String);
BEGIN
  IF n = 1 THEN s := "NEXT sans FOR"
  ELSIF n = 2 THEN s := "Erreur de syntaxe"
  ELSIF n = 3 THEN s := "RETURN sans GOSUB"
  ELSIF n = 4 THEN s := "Plus de DATA"
  ELSIF n = 5 THEN s := "Appel de fonction illégal"
  ELSIF n = 6 THEN s := "Dépassement de capacité"
  ELSIF n = 7 THEN s := "Mémoire insuffisante"
  ELSIF n = 8 THEN s := "Numéro de ligne indéfini"
  ELSIF n = 9 THEN s := "Indice hors limites"
  ELSIF n = 10 THEN s := "Définition en double"
  ELSIF n = 11 THEN s := "Division par zéro"
  ELSIF n = 12 THEN s := "Illégal en mode direct"
  ELSIF n = 13 THEN s := "Types incompatibles"
  ELSIF n = 15 THEN s := "Chaîne trop longue"
  ELSIF n = 17 THEN s := "Impossible de continuer"
  ELSIF n = 18 THEN s := "Fonction utilisateur non définie"
  ELSIF n = 19 THEN s := "Pas de RESUME"
  ELSIF n = 20 THEN s := "RESUME sans erreur"
  ELSIF n = 22 THEN s := "Opérande manquant"
  ELSIF n = 26 THEN s := "FOR sans NEXT"
  ELSIF n = 29 THEN s := "WHILE sans WEND"
  ELSIF n = 30 THEN s := "WEND sans WHILE"
  ELSIF n = 52 THEN s := "Mauvais numéro de fichier"
  ELSIF n = 53 THEN s := "Fichier introuvable"
  ELSIF n = 54 THEN s := "Mauvais mode de fichier"
  ELSIF n = 55 THEN s := "Fichier déjà ouvert"
  ELSIF n = 62 THEN s := "Lecture au-delà de la fin"
  ELSIF n = 64 THEN s := "Mauvais nom de fichier"
  ELSIF n = 73 THEN s := "Fonction avancée"
  ELSIF n = 75 THEN s := "Erreur d'accès chemin/fichier"
  ELSE s := "Erreur non imprimable"
  END
END ErrText;

(* ------------------------------ Analyse ------------------------------ *)

PROCEDURE SkipSp;
BEGIN
  WHILE (buf[pos] = " ") OR (buf[pos] = 9X) DO INC(pos) END
END SkipSp;

PROCEDURE Peek(): CHAR;
BEGIN
  SkipSp
  RETURN buf[pos]
END Peek;

PROCEDURE Accept(c: CHAR): BOOLEAN;
VAR ok: BOOLEAN;
BEGIN
  ok := Peek() = c;
  IF ok THEN INC(pos) END
  RETURN ok
END Accept;

PROCEDURE Expect(c: CHAR);
BEGIN
  IF ~Accept(c) THEN SyntaxError END
END Expect;

(* Mot réservé : il ne doit pas être suivi d'une lettre (GOTO100 est accepté). *)
PROCEDURE Match(kw: ARRAY OF CHAR): BOOLEAN;
VAR i: INTEGER; ok: BOOLEAN;
BEGIN
  SkipSp; i := 0;
  WHILE (i < LEN(kw)) & (kw[i] # 0X) & (Upper(buf[pos + i]) = kw[i]) DO INC(i) END;
  ok := (i = LEN(kw)) OR (kw[i] = 0X);
  IF ok & IsLetter(kw[i - 1]) THEN ok := ~IsLetter(buf[pos + i]) END;
  IF ok THEN INC(pos, i) END
  RETURN ok
END Match;

(* FN peut être collé au nom de la fonction : FNA(X). *)
PROCEDURE MatchFn(): BOOLEAN;
VAR ok: BOOLEAN;
BEGIN
  SkipSp;
  ok := (Upper(buf[pos]) = "F") & (Upper(buf[pos + 1]) = "N");
  IF ok THEN INC(pos, 2) END
  RETURN ok
END MatchFn;

PROCEDURE ExpectWord(kw: ARRAY OF CHAR);
BEGIN
  IF ~Match(kw) THEN SyntaxError END
END ExpectWord;

PROCEDURE AtEnd(): BOOLEAN;
VAR c: CHAR; save: INTEGER; res: BOOLEAN;
BEGIN
  c := Peek();
  res := (c = 0X) OR (c = ":") OR (c = 27X);
  IF ~res THEN
    save := pos; res := Match("ELSE"); pos := save
  END
  RETURN res
END AtEnd;

(* Prochain identificateur hors chaînes et commentaires, à partir de i. *)
PROCEDURE NextWord(s: ARRAY OF CHAR; VAR i: INTEGER; VAR w: Name): BOOLEAN;
VAR found, digitsOnly: BOOLEAN; n, letters, k: INTEGER;
BEGIN
  found := FALSE;
  WHILE ~found & (s[i] # 0X) DO
    IF s[i] = 22X THEN
      INC(i);
      WHILE (s[i] # 0X) & (s[i] # 22X) DO INC(i) END;
      IF s[i] # 0X THEN INC(i) END
    ELSIF s[i] = 27X THEN i := SLen(s)
    ELSIF IsLetter(s[i]) THEN
      n := 0; letters := 0; digitsOnly := TRUE;
      WHILE IsLetter(s[i]) OR IsDigit(s[i]) OR (s[i] = ".") OR (s[i] = "$") DO
        IF IsLetter(s[i]) & (letters = n) THEN INC(letters)
        ELSIF ~IsDigit(s[i]) THEN digitsOnly := FALSE
        END;
        IF n < LEN(w) - 1 THEN w[n] := Upper(s[i]); INC(n) END;
        INC(i)
      END;
      w[n] := 0X;
      IF digitsOnly & (letters < n) THEN
        w[letters] := 0X;
        k := n - letters; DEC(i, k)
      END;
      IF w = "REM" THEN i := SLen(s) ELSE found := TRUE END
    ELSE INC(i)
    END
  END
  RETURN found
END NextWord;

(* Saute le contenu d'une instruction DATA. *)
PROCEDURE SkipData(s: ARRAY OF CHAR; VAR i: INTEGER);
VAR quoted: BOOLEAN;
BEGIN
  quoted := FALSE;
  WHILE (s[i] # 0X) & (quoted OR (s[i] # ":")) DO
    IF s[i] = 22X THEN quoted := ~quoted END;
    INC(i)
  END
END SkipData;

(* ------------------------------ Programme ------------------------------ *)

PROCEDURE FindLine(num: INTEGER; VAR i: INTEGER): BOOLEAN;
BEGIN
  i := 0;
  WHILE (i < nLines) & (lines[i].num < num) DO INC(i) END
  RETURN (i < nLines) & (lines[i].num = num)
END FindLine;

PROCEDURE StoreLine(num: INTEGER; text: ARRAY OF CHAR);
VAR i, k: INTEGER; found: BOOLEAN; p: LinePtr;
BEGIN
  found := FindLine(num, i);
  IF text[0] = 0X THEN
    IF found THEN
      FOR k := i TO nLines - 2 DO lines[k] := lines[k + 1] END;
      DEC(nLines)
    ELSE Error(8)
    END
  ELSIF found THEN Copy(text, lines[i].text)
  ELSIF nLines >= MaxLine THEN Error(7)
  ELSE
    FOR k := nLines TO i + 1 BY -1 DO lines[k] := lines[k - 1] END;
    NEW(p); p.num := num; Copy(text, p.text);
    lines[i] := p; INC(nLines)
  END
END StoreLine;

(* Si s commence par un numéro, range la ligne dans le programme. *)
PROCEDURE NumberedLine(s: ARRAY OF CHAR): BOOLEAN;
VAR i, num: INTEGER; t: String; res: BOOLEAN;
BEGIN
  i := 0;
  WHILE s[i] = " " DO INC(i) END;
  res := IsDigit(s[i]);
  IF res THEN
    num := 0;
    WHILE IsDigit(s[i]) DO
      IF num <= 65529 THEN num := num * 10 + DigitVal(s[i]) END;
      INC(i)
    END;
    IF s[i] = " " THEN INC(i) END;
    Sub(s, i, MaxStr, t);
    IF num > 65529 THEN Error(2) ELSE StoreLine(num, t) END
  END
  RETURN res
END NumberedLine;

PROCEDURE SetLine(i: INTEGER);
BEGIN
  cur := i; pos := 0;
  IF i < 0 THEN buf := direct ELSE buf := lines[i].text END
END SetLine;

PROCEDURE MoveTo(i, p: INTEGER);
BEGIN
  SetLine(i); pos := p
END MoveTo;

(* ------------------------------ Variables ------------------------------ *)

PROCEDURE CloseFile(n: INTEGER);
BEGIN
  IF files[n].mode # 0X THEN
    IF files[n].mode = "O" THEN Files.Register(files[n].f) END;
    Files.Close(files[n].f);
    files[n].mode := 0X; files[n].f := NIL
  END
END CloseFile;

PROCEDURE CloseAll;
VAR i: INTEGER;
BEGIN
  FOR i := 1 TO MaxFile DO CloseFile(i) END
END CloseAll;

PROCEDURE ClearVars;
VAR i: INTEGER;
BEGIN
  CloseAll;
  nSyms := 0; nCells := 0; nFns := 0; fnDepth := 0;
  FOR i := 0 TO 25 DO defType[i] := "!" END;
  optBase := 0; fsp := 0; gsp := 0; wsp := 0;
  onErr := -1; inHandler := FALSE; errNum := 0; errLine := 0;
  dataLine := 0; dataPos := 0; inData := FALSE; contLine := -1
END ClearVars;

PROCEDURE NewProgram;
BEGIN
  nLines := 0; ClearVars
END NewProgram;

(* Lit un nom de variable, avec son suffixe de type explicite ou implicite. *)
PROCEDURE ReadName(VAR k: Name);
VAR n: INTEGER; c: CHAR;
BEGIN
  n := 0; c := Peek();
  IF ~IsLetter(c) THEN k := "A!"; SyntaxError
  ELSE
    WHILE IsLetter(buf[pos]) OR IsDigit(buf[pos]) OR (buf[pos] = ".") DO
      IF n < 40 THEN k[n] := Upper(buf[pos]); INC(n) END;
      INC(pos)
    END;
    c := buf[pos];
    IF (c = "$") OR (c = "%") OR (c = "!") OR (c = "#") THEN INC(pos)
    ELSE c := defType[ORD(k[0]) - ORD("A")]
    END;
    k[n] := c; k[n + 1] := 0X
  END
END ReadName;

PROCEDURE Suffix(k: Name): CHAR;
BEGIN
  RETURN k[SLen(k) - 1]
END Suffix;

PROCEDURE FindSym(k: Name; isArr: BOOLEAN): INTEGER;
VAR i, res: INTEGER;
BEGIN
  res := -1; i := 0;
  WHILE (res < 0) & (i < nSyms) DO
    IF (syms[i].isArr = isArr) & (syms[i].name = k) THEN res := i END;
    INC(i)
  END
  RETURN res
END FindSym;

PROCEDURE NewSym(k: Name; isArr: BOOLEAN; size: INTEGER): INTEGER;
VAR i, res: INTEGER;
BEGIN
  IF (nSyms >= MaxSym) OR (size > MaxCell - nCells) THEN Error(7); res := -1
  ELSE
    res := nSyms; INC(nSyms);
    syms[res].name := k; syms[res].isArr := isArr;
    syms[res].base := nCells; syms[res].size := size; syms[res].ndim := 0;
    FOR i := nCells TO nCells + size - 1 DO cells[i].n := 0.0; cells[i].p := NIL END;
    INC(nCells, size)
  END
  RETURN res
END NewSym;

PROCEDURE MakeArray(k: Name; ndim: INTEGER; dim: ARRAY OF INTEGER): INTEGER;
VAR i, size, n, res: INTEGER;
BEGIN
  size := 1;
  FOR i := 0 TO ndim - 1 DO
    n := dim[i] - optBase + 1;
    IF (n <= 0) OR (size > MaxCell DIV n) THEN size := MaxCell + 1
    ELSE size := size * n
    END
  END;
  res := NewSym(k, TRUE, size);
  IF res >= 0 THEN
    syms[res].ndim := ndim;
    FOR i := 0 TO ndim - 1 DO syms[res].dim[i] := dim[i] END
  END
  RETURN res
END MakeArray;

PROCEDURE ToInt(x: LONGREAL): INTEGER;
VAR k: INTEGER;
BEGIN
  IF (x >= -32768.5) & (x < 32767.5) THEN k := FLOOR(x + 0.5) ELSE k := 0; Error(6) END
  RETURN k
END ToInt;

PROCEDURE EvalNum(): LONGREAL;
VAR v: Value;
BEGIN
  evalExpr(v);
  IF v.isStr THEN Error(13); v.n := 0.0 END
  RETURN v.n
END EvalNum;

PROCEDURE EvalInt(): INTEGER;
BEGIN
  RETURN ToInt(EvalNum())
END EvalInt;

PROCEDURE EvalStr(VAR s: String);
VAR v: Value;
BEGIN
  evalExpr(v);
  IF ~v.isStr THEN Error(13); s[0] := 0X ELSE s := v.s END
END EvalStr;

(* Référence à une variable simple ou à un élément de tableau : indice de cellule.
   Retourne -1 en cas d'erreur. *)
PROCEDURE VarRef(VAR k: Name): INTEGER;
VAR
  i, n, s, off, res: INTEGER;
  idx, dim: ARRAY MaxDim OF INTEGER;
BEGIN
  ReadName(k); res := -1;
  IF err = 0 THEN
    IF Accept("(") OR Accept("[") THEN
      n := 0;
      REPEAT
        IF n < MaxDim THEN idx[n] := EvalInt(); INC(n) ELSE Error(9) END
      UNTIL ~Accept(",");
      IF ~Accept(")") THEN Expect("]") END;
      IF err = 0 THEN
        s := FindSym(k, TRUE);
        IF s < 0 THEN
          FOR i := 0 TO n - 1 DO dim[i] := 10 END;
          s := MakeArray(k, n, dim)
        END;
        IF s >= 0 THEN
          IF syms[s].ndim # n THEN Error(9)
          ELSE
            off := 0;
            FOR i := 0 TO n - 1 DO
              IF (idx[i] < optBase) OR (idx[i] > syms[s].dim[i]) THEN Error(9)
              ELSE off := off * (syms[s].dim[i] - optBase + 1) + idx[i] - optBase
              END
            END;
            IF err = 0 THEN res := syms[s].base + off END
          END
        END
      END
    ELSE
      s := FindSym(k, FALSE);
      IF s < 0 THEN s := NewSym(k, FALSE, 1) END;
      IF s >= 0 THEN res := syms[s].base END
    END
  END
  RETURN res
END VarRef;

PROCEDURE Load(cell: INTEGER; type: CHAR; VAR v: Value);
BEGIN
  v.isStr := type = "$"; v.dbl := type = "#"; v.n := 0.0; v.s[0] := 0X;
  IF cell >= 0 THEN
    IF ~v.isStr THEN v.n := cells[cell].n
    ELSIF cells[cell].p # NIL THEN v.s := cells[cell].p.s
    END
  END
END Load;

PROCEDURE Store(cell: INTEGER; type: CHAR; VAR v: Value);
VAR p: StrPtr;
BEGIN
  IF (err = 0) & (cell >= 0) THEN
    IF v.isStr # (type = "$") THEN Error(13)
    ELSIF v.isStr THEN
      NEW(p); p.s := v.s; cells[cell].p := p
    ELSIF type = "%" THEN cells[cell].n := FLT(ToInt(v.n))
    ELSE cells[cell].n := v.n
    END
  END
END Store;

PROCEDURE StoreString(cell: INTEGER; type: CHAR; s: ARRAY OF CHAR);
VAR v: Value;
BEGIN
  v.isStr := TRUE; v.dbl := FALSE; v.n := 0.0; Copy(s, v.s);
  Store(cell, type, v)
END StoreString;

(* Affecte à une variable un texte saisi (INPUT, READ). *)
PROCEDURE StoreText(cell: INTEGER; type: CHAR; s: ARRAY OF CHAR): BOOLEAN;
VAR i: INTEGER; v: Value; neg, ok, any: BOOLEAN;
BEGIN
  ok := TRUE;
  IF type = "$" THEN StoreString(cell, type, s)
  ELSE
    v.isStr := FALSE; v.s[0] := 0X; i := 0;
    WHILE s[i] = " " DO INC(i) END;
    neg := s[i] = "-";
    IF (s[i] = "-") OR (s[i] = "+") THEN INC(i) END;
    any := ScanNum(s, i, v.n, v.dbl);
    IF neg THEN v.n := -v.n END;
    WHILE s[i] = " " DO INC(i) END;
    ok := s[i] = 0X;
    IF ok THEN Store(cell, type, v) END
  END
  RETURN ok
END StoreText;

(* ------------------------------ Fichiers ------------------------------ *)

PROCEDURE FileNumber(mode: CHAR): INTEGER;
VAR n: INTEGER;
BEGIN
  n := EvalInt();
  IF err # 0 THEN n := 0
  ELSIF (n < 1) OR (n > MaxFile) THEN Error(52); n := 0
  ELSIF files[n].mode = 0X THEN Error(52); n := 0
  ELSIF (mode = "I") & (files[n].mode # "I") THEN Error(54); n := 0
  ELSIF (mode = "O") & (files[n].mode = "I") THEN Error(54); n := 0
  END
  RETURN n
END FileNumber;

PROCEDURE FileEof(n: INTEGER): BOOLEAN;
BEGIN
  RETURN Files.Pos(files[n].r) >= Files.Length(files[n].f)
END FileEof;

PROCEDURE FileGet(n: INTEGER; VAR c: CHAR);
VAR b: BYTE;
BEGIN
  Files.Read(files[n].r, b);
  IF files[n].r.eof THEN c := 0X ELSE c := CHR(b) END
END FileGet;

PROCEDURE FilePut(VAR r: Files.Rider; s: ARRAY OF CHAR);
VAR i: INTEGER;
BEGIN
  i := 0;
  WHILE (i < LEN(s)) & (s[i] # 0X) DO Files.Write(r, ORD(s[i])); INC(i) END
END FilePut;

(* Écriture sur la console (dev = 0) ou dans un fichier. *)
PROCEDURE Emit(dev: INTEGER; s: ARRAY OF CHAR);
BEGIN
  IF err = 0 THEN
    IF dev = 0 THEN Print(s)
    ELSE FilePut(files[dev].r, s); INC(files[dev].col, SLen(s))
    END
  END
END Emit;

PROCEDURE EmitLn(dev: INTEGER);
BEGIN
  IF err = 0 THEN
    IF dev = 0 THEN NewLine
    ELSE Files.Write(files[dev].r, 10); files[dev].col := 0
    END
  END
END EmitLn;

PROCEDURE ColumnOf(dev: INTEGER): INTEGER;
VAR c: INTEGER;
BEGIN
  IF dev = 0 THEN c := column ELSE c := files[dev].col END
  RETURN c
END ColumnOf;

PROCEDURE PadTo(dev, col: INTEGER);
BEGIN
  WHILE (err = 0) & (ColumnOf(dev) < col) DO Emit(dev, " ") END
END PadTo;

(* ------------------------------ Expressions ------------------------------ *)

PROCEDURE SetNum(VAR v: Value; x: LONGREAL);
BEGIN
  v.isStr := FALSE; v.dbl := FALSE; v.n := x; v.s[0] := 0X
END SetNum;

PROCEDURE SetStr(VAR v: Value; s: ARRAY OF CHAR);
BEGIN
  v.isStr := TRUE; v.dbl := FALSE; v.n := 0.0; Copy(s, v.s)
END SetStr;

PROCEDURE Random(): LONGREAL;
BEGIN
  seed := seed * 214013.0 + 2531011.0;
  seed := seed - FLT(FLOOR(seed / 16777216.0)) * 16777216.0
  RETURN seed / 16777216.0
END Random;

PROCEDURE ArgNum(): LONGREAL;
VAR x: LONGREAL;
BEGIN
  Expect("("); x := EvalNum(); Expect(")")
  RETURN x
END ArgNum;

PROCEDURE ArgStr(VAR s: String);
BEGIN
  Expect("("); EvalStr(s); Expect(")")
END ArgStr;

PROCEDURE BaseStr(x: LONGREAL; base: INTEGER; VAR s: String);
VAR k, n: INTEGER; d: ARRAY 32 OF CHAR;
BEGIN
  IF (x < -32768.0) OR (x > 65535.0) THEN Error(6); k := 0
  ELSE k := FLOOR(x + 0.5)
  END;
  IF k < 0 THEN INC(k, 65536) END;
  n := 0;
  REPEAT
    IF k MOD base < 10 THEN d[n] := CHR(ORD("0") + k MOD base)
    ELSE d[n] := CHR(ORD("A") + k MOD base - 10)
    END;
    k := k DIV base; INC(n)
  UNTIL k = 0;
  s[0] := 0X;
  WHILE n > 0 DO DEC(n); AddChar(s, d[n]) END
END BaseStr;

PROCEDURE CallFn(VAR v: Value);
VAR
  k: Name;
  i, f, n, np, m, retLine, retPos: INTEGER;
  args: ARRAY 4 OF Value;
  saved: ARRAY 4 OF Value;
  ref: ARRAY 4 OF INTEGER;
  type: ARRAY 4 OF CHAR;
  p: Name;
BEGIN
  SetNum(v, 0.0);
  ReadName(k); f := -1;
  FOR i := 0 TO nFns - 1 DO
    IF fns[i].name = k THEN f := i END
  END;
  IF f < 0 THEN Error(18)
  ELSIF fnDepth >= 16 THEN Error(7)
  ELSE
    n := 0;
    IF Accept("(") THEN
      REPEAT
        IF n < 4 THEN evalExpr(args[n]); INC(n) ELSE SyntaxError END
      UNTIL ~Accept(",");
      Expect(")")
    END;
    IF err = 0 THEN
      retLine := cur; retPos := pos;
      MoveTo(fns[f].line, fns[f].pos);
      np := 0;
      IF Accept("(") THEN
        REPEAT
          IF np < n THEN
            ref[np] := VarRef(p); type[np] := Suffix(p);
            Load(ref[np], type[np], saved[np]);
            Store(ref[np], type[np], args[np]);
            INC(np)
          ELSE SyntaxError
          END
        UNTIL ~Accept(",");
        Expect(")")
      END;
      IF np # n THEN SyntaxError END;
      Expect("=");
      INC(fnDepth);
      IF err = 0 THEN evalExpr(v) END;
      DEC(fnDepth);
      IF (err = 0) & (v.isStr # (Suffix(k) = "$")) THEN Error(13) END;
      (* restauration des paramètres, même après une erreur *)
      m := err; err := 0;
      FOR i := 0 TO np - 1 DO Store(ref[i], type[i], saved[i]) END;
      err := m;
      MoveTo(retLine, retPos);
      IF err # 0 THEN pos := SLen(buf) END
    END
  END
END CallFn;

PROCEDURE Instr(VAR v: Value);
VAR a, b: String; start, i, j, na, nb, found: INTEGER; x: Value;
BEGIN
  Expect("(");
  start := 1;
  evalExpr(x);
  IF ~x.isStr THEN
    start := ToInt(x.n); Expect(","); EvalStr(a)
  ELSE a := x.s
  END;
  Expect(","); EvalStr(b); Expect(")");
  na := SLen(a); nb := SLen(b); found := 0;
  IF start < 1 THEN Error(5)
  ELSE
    i := start - 1;
    WHILE (found = 0) & (i < na) & (i + nb <= na) DO
      j := 0;
      WHILE (j < nb) & (a[i + j] = b[j]) DO INC(j) END;
      IF j = nb THEN found := i + 1 END;
      INC(i)
    END
  END;
  SetNum(v, FLT(found))
END Instr;

(* Fonctions intégrées. Retourne FALSE si le mot n'en est pas une. *)
PROCEDURE Builtin(VAR v: Value): BOOLEAN;
VAR
  x, y: LONGREAL;
  s, t: String;
  n, m, i: INTEGER;
  c: CHAR;
  a: Value;
  res: BOOLEAN;
BEGIN
  res := TRUE; SetNum(v, 0.0);
  IF Match("ABS") THEN v.n := ABS(ArgNum())
  ELSIF Match("INT") THEN v.n := Int(ArgNum())
  ELSIF Match("FIX") THEN
    x := ArgNum(); v.n := Int(ABS(x));
    IF x < 0.0 THEN v.n := -v.n END
  ELSIF Match("CINT") THEN v.n := FLT(ToInt(ArgNum()))
  ELSIF Match("CSNG") THEN v.n := ArgNum()
  ELSIF Match("CDBL") THEN v.n := ArgNum(); v.dbl := TRUE
  ELSIF Match("SGN") THEN
    x := ArgNum();
    IF x > 0.0 THEN v.n := 1.0 ELSIF x < 0.0 THEN v.n := -1.0 END
  ELSIF Match("SQR") THEN
    x := ArgNum();
    IF x < 0.0 THEN Error(5) ELSE v.n := MathL.sqrt(x) END
  ELSIF Match("LOG") THEN
    x := ArgNum();
    IF x <= 0.0 THEN Error(5) ELSE v.n := MathL.ln(x) END
  ELSIF Match("EXP") THEN
    x := ArgNum();
    IF x > 709.0 THEN Error(6) ELSE v.n := MathL.exp(x) END
  ELSIF Match("SIN") THEN v.n := MathL.sin(ArgNum())
  ELSIF Match("COS") THEN v.n := MathL.cos(ArgNum())
  ELSIF Match("TAN") THEN
    x := ArgNum(); y := MathL.cos(x);
    IF y = 0.0 THEN Error(6) ELSE v.n := MathL.sin(x) / y END
  ELSIF Match("ATN") THEN v.n := MathL.arctan(ArgNum())
  ELSIF Match("RND") THEN
    x := 1.0;
    IF Peek() = "(" THEN x := ArgNum() END;
    IF x < 0.0 THEN
      seed := Int(ABS(x) * 1000.0);
      seed := seed - Int(seed / 16777216.0) * 16777216.0
    END;
    IF x = 0.0 THEN v.n := seed / 16777216.0 ELSE v.n := Random() END
  ELSIF Match("LEN") THEN ArgStr(s); v.n := FLT(SLen(s))
  ELSIF Match("VAL") THEN
    ArgStr(s); i := 0;
    WHILE s[i] = " " DO INC(i) END;
    c := s[i];
    IF (c = "-") OR (c = "+") THEN INC(i) END;
    res := ScanNum(s, i, v.n, v.dbl); res := TRUE;
    IF c = "-" THEN v.n := -v.n END
  ELSIF Match("ASC") THEN
    ArgStr(s);
    IF s[0] = 0X THEN Error(5) ELSE v.n := FLT(ORD(s[0])) END
  ELSIF Match("CHR$") THEN
    n := ToInt(ArgNum());
    IF (n < 0) OR (n > 255) THEN Error(5); n := 0 END;
    SetStr(v, ""); v.s[0] := CHR(n); v.s[1] := 0X
  ELSIF Match("STR$") THEN
    Expect("("); evalExpr(a); Expect(")");
    IF a.isStr THEN Error(13) END;
    NumStr(a.n, a.dbl, t);
    SetStr(v, "");
    IF a.n >= 0.0 THEN AddChar(v.s, " ") END;
    Append(v.s, t)
  ELSIF Match("LEFT$") THEN
    Expect("("); EvalStr(s); Expect(","); n := EvalInt(); Expect(")");
    IF n < 0 THEN Error(5); n := 0 END;
    SetStr(v, ""); Sub(s, 0, n, v.s)
  ELSIF Match("RIGHT$") THEN
    Expect("("); EvalStr(s); Expect(","); n := EvalInt(); Expect(")");
    IF n < 0 THEN Error(5); n := 0 END;
    m := SLen(s) - n;
    IF m < 0 THEN m := 0 END;
    SetStr(v, ""); Sub(s, m, n, v.s)
  ELSIF Match("MID$") THEN
    Expect("("); EvalStr(s); Expect(","); n := EvalInt(); m := MaxStr;
    IF Accept(",") THEN m := EvalInt() END;
    Expect(")");
    IF (n < 1) OR (m < 0) THEN Error(5); n := 1; m := 0 END;
    SetStr(v, ""); Sub(s, n - 1, m, v.s)
  ELSIF Match("INSTR") THEN Instr(v)
  ELSIF Match("SPACE$") THEN
    n := ToInt(ArgNum());
    IF (n < 0) OR (n > 255) THEN Error(5); n := 0 END;
    SetStr(v, "");
    FOR i := 1 TO n DO AddChar(v.s, " ") END
  ELSIF Match("STRING$") THEN
    Expect("("); n := EvalInt(); Expect(",");
    evalExpr(a); Expect(")");
    IF a.isStr THEN c := a.s[0] ELSE m := ToInt(a.n); c := CHR(ABS(m) MOD 256) END;
    IF (n < 0) OR (n > 255) THEN Error(5); n := 0 END;
    SetStr(v, "");
    FOR i := 1 TO n DO AddChar(v.s, c) END
  ELSIF Match("HEX$") THEN x := ArgNum(); SetStr(v, ""); BaseStr(x, 16, v.s)
  ELSIF Match("OCT$") THEN x := ArgNum(); SetStr(v, ""); BaseStr(x, 8, v.s)
  ELSIF Match("LTRIM$") THEN
    ArgStr(s); i := 0;
    WHILE s[i] = " " DO INC(i) END;
    SetStr(v, ""); Sub(s, i, MaxStr, v.s)
  ELSIF Match("RTRIM$") THEN
    ArgStr(s); n := SLen(s);
    WHILE (n > 0) & (s[n - 1] = " ") DO DEC(n) END;
    SetStr(v, ""); Sub(s, 0, n, v.s)
  ELSIF Match("TRIM$") THEN
    ArgStr(s); n := SLen(s); i := 0;
    WHILE (n > 0) & (s[n - 1] = " ") DO DEC(n) END;
    WHILE (i < n) & (s[i] = " ") DO INC(i) END;
    SetStr(v, ""); Sub(s, i, n - i, v.s)
  ELSIF Match("POS") THEN x := ArgNum(); v.n := FLT(column + 1)
  ELSIF Match("FRE") THEN
    Expect("("); evalExpr(a); Expect(")");
    v.n := FLT(MaxCell - nCells)
  ELSIF Match("EOF") THEN
    Expect("("); n := FileNumber("I"); Expect(")");
    IF n > 0 THEN
      IF FileEof(n) THEN v.n := -1.0 END
    END
  ELSIF Match("LOF") THEN
    Expect("("); n := FileNumber(" "); Expect(")");
    IF n > 0 THEN v.n := FLT(Files.Length(files[n].f)) END
  ELSIF Match("ERR") THEN v.n := FLT(errNum)
  ELSIF Match("ERL") THEN v.n := FLT(errLine)
  ELSIF MatchFn() THEN CallFn(v)
  ELSE res := FALSE
  END
  RETURN res
END Builtin;

PROCEDURE Primary(VAR v: Value);
VAR c: CHAR; k: Name; ref: INTEGER; x: LONGREAL; dbl: BOOLEAN;
BEGIN
  SetNum(v, 0.0);
  c := Peek();
  IF c = "(" THEN INC(pos); evalExpr(v); Expect(")")
  ELSIF c = 22X THEN
    INC(pos); v.isStr := TRUE;
    WHILE (buf[pos] # 0X) & (buf[pos] # 22X) DO AddChar(v.s, buf[pos]); INC(pos) END;
    IF buf[pos] = 22X THEN INC(pos) END
  ELSIF IsDigit(c) OR (c = ".") OR (c = "&") THEN
    IF ScanNum(buf, pos, x, dbl) THEN v.n := x; v.dbl := dbl ELSE SyntaxError END
  ELSIF IsLetter(c) THEN
    IF ~Builtin(v) THEN
      ref := VarRef(k);
      Load(ref, Suffix(k), v)
    END
  ELSIF AtEnd() THEN Error(22)
  ELSE SyntaxError
  END
END Primary;

PROCEDURE CheckNums(VAR a, b: Value);
BEGIN
  IF a.isStr OR b.isStr THEN Error(13) END;
  a.dbl := a.dbl OR b.dbl
END CheckNums;

PROCEDURE Power(VAR v: Value);
VAR r: Value; neg: BOOLEAN; x: LONGREAL;
BEGIN
  Primary(v);
  WHILE Accept("^") DO
    neg := Accept("-");
    Primary(r); CheckNums(v, r);
    IF neg THEN r.n := -r.n END;
    IF err = 0 THEN
      IF r.n = 0.0 THEN v.n := 1.0
      ELSIF v.n = 0.0 THEN
        IF r.n < 0.0 THEN Error(11) END
      ELSIF (v.n < 0.0) & (r.n # Int(r.n)) THEN Error(5)
      ELSIF r.n * MathL.ln(ABS(v.n)) > 709.0 THEN Error(6)
      ELSE
        x := MathL.power(ABS(v.n), r.n);
        IF (v.n < 0.0) & (Int(r.n / 2.0) * 2.0 # r.n) THEN x := -x END;
        v.n := x
      END
    END
  END
END Power;

PROCEDURE Unary(VAR v: Value);
BEGIN
  IF Accept("-") THEN
    Unary(v);
    IF v.isStr THEN Error(13) ELSE v.n := -v.n END
  ELSIF Accept("+") THEN Unary(v)
  ELSE Power(v)
  END
END Unary;

PROCEDURE Term(VAR v: Value);
VAR r: Value; op: CHAR;
BEGIN
  Unary(v);
  WHILE (Peek() = "*") OR (Peek() = "/") DO
    op := buf[pos]; INC(pos);
    Unary(r); CheckNums(v, r);
    IF err = 0 THEN
      IF op = "*" THEN v.n := v.n * r.n
      ELSIF r.n = 0.0 THEN Error(11)
      ELSE v.n := v.n / r.n
      END
    END
  END
END Term;

(* Division entière et MOD : troncature vers zéro. *)
PROCEDURE IntDivide(VAR v, r: Value; isMod: BOOLEAN);
VAR a, b, q: INTEGER;
BEGIN
  CheckNums(v, r);
  a := ToInt(v.n); b := ToInt(r.n);
  IF err = 0 THEN
    IF b = 0 THEN Error(11)
    ELSE
      q := ABS(a) DIV ABS(b);
      IF (a < 0) # (b < 0) THEN q := -q END;
      IF isMod THEN v.n := FLT(a - q * b) ELSE v.n := FLT(q) END
    END
  END
END IntDivide;

PROCEDURE IntQuot(VAR v: Value);
VAR r: Value;
BEGIN
  Term(v);
  WHILE Accept("\") DO Term(r); IntDivide(v, r, FALSE) END
END IntQuot;

PROCEDURE Modulo(VAR v: Value);
VAR r: Value;
BEGIN
  IntQuot(v);
  WHILE Match("MOD") DO IntQuot(r); IntDivide(v, r, TRUE) END
END Modulo;

PROCEDURE Sum(VAR v: Value);
VAR r: Value; op: CHAR;
BEGIN
  Modulo(v);
  WHILE (Peek() = "+") OR (Peek() = "-") DO
    op := buf[pos]; INC(pos);
    Modulo(r);
    IF (op = "+") & v.isStr & r.isStr THEN
      IF SLen(v.s) + SLen(r.s) > MaxStr - 1 THEN Error(15) ELSE Append(v.s, r.s) END
    ELSE
      CheckNums(v, r);
      IF op = "+" THEN v.n := v.n + r.n ELSE v.n := v.n - r.n END
    END
  END
END Sum;

PROCEDURE Compare(VAR v: Value);
VAR r: Value; lt, eq, gt, less, same: BOOLEAN; c: CHAR;
BEGIN
  Sum(v);
  WHILE (Peek() = "=") OR (Peek() = "<") OR (Peek() = ">") DO
    lt := FALSE; eq := FALSE; gt := FALSE;
    REPEAT
      c := buf[pos]; INC(pos);
      IF c = "<" THEN lt := TRUE ELSIF c = ">" THEN gt := TRUE ELSE eq := TRUE END
    UNTIL (Peek() # "=") & (Peek() # "<") & (Peek() # ">");
    Sum(r);
    IF v.isStr # r.isStr THEN Error(13) END;
    IF v.isStr THEN less := v.s < r.s; same := v.s = r.s
    ELSE less := v.n < r.n; same := v.n = r.n
    END;
    IF lt & less OR eq & same OR gt & ~less & ~same THEN SetNum(v, -1.0)
    ELSE SetNum(v, 0.0)
    END
  END
END Compare;

(* Opérateurs logiques sur des entiers de 16 bits. *)
PROCEDURE Bits(a, b: INTEGER; op: CHAR): INTEGER;
VAR i, res, weight: INTEGER; x, y, z: BOOLEAN;
BEGIN
  a := a MOD 65536; b := b MOD 65536; res := 0; weight := 1;
  FOR i := 0 TO 15 DO
    x := ODD(a); y := ODD(b);
    IF op = "A" THEN z := x & y
    ELSIF op = "O" THEN z := x OR y
    ELSIF op = "X" THEN z := x # y
    ELSIF op = "E" THEN z := x = y
    ELSE z := ~x OR y
    END;
    IF z THEN INC(res, weight) END;
    a := a DIV 2; b := b DIV 2; weight := weight * 2
  END;
  IF res >= 32768 THEN DEC(res, 65536) END
  RETURN res
END Bits;

PROCEDURE Logical(VAR v: Value; VAR r: Value; op: CHAR);
VAR a, b: INTEGER;
BEGIN
  CheckNums(v, r);
  a := ToInt(v.n); b := ToInt(r.n);
  IF err = 0 THEN SetNum(v, FLT(Bits(a, b, op))) END
END Logical;

PROCEDURE Not(VAR v: Value);
BEGIN
  IF Match("NOT") THEN
    Not(v);
    IF v.isStr THEN Error(13)
    ELSE v.n := FLT(-ToInt(v.n) - 1)
    END
  ELSE Compare(v)
  END
END Not;

PROCEDURE And(VAR v: Value);
VAR r: Value;
BEGIN
  Not(v);
  WHILE Match("AND") DO Not(r); Logical(v, r, "A") END
END And;

PROCEDURE Or(VAR v: Value);
VAR r: Value;
BEGIN
  And(v);
  WHILE Match("OR") DO And(r); Logical(v, r, "O") END
END Or;

PROCEDURE Xor(VAR v: Value);
VAR r: Value;
BEGIN
  Or(v);
  WHILE Match("XOR") DO Or(r); Logical(v, r, "X") END
END Xor;

PROCEDURE Eqv(VAR v: Value);
VAR r: Value;
BEGIN
  Xor(v);
  WHILE Match("EQV") DO Xor(r); Logical(v, r, "E") END
END Eqv;

PROCEDURE Imp(VAR v: Value);
VAR r: Value;
BEGIN
  Eqv(v);
  WHILE Match("IMP") DO Eqv(r); Logical(v, r, "I") END
END Imp;

(* ------------------------------ PRINT ------------------------------ *)

(* Ajoute à out le nombre x selon le champ numérique f de PRINT USING. *)
PROCEDURE FormatNum(f: String; x: LONGREAL; VAR out: String);
VAR
  i, decimals, width, k, n, lead: INTEGER;
  comma, dot, plus, dollar, neg: BOOLEAN;
  scale, ip, fp, q: LONGREAL;
  d, t: String;
BEGIN
  decimals := 0; width := SLen(f);
  comma := FALSE; dot := FALSE; plus := f[0] = "+"; dollar := FALSE;
  FOR i := 0 TO width - 1 DO
    IF f[i] = "." THEN dot := TRUE
    ELSIF f[i] = "," THEN comma := TRUE
    ELSIF f[i] = "$" THEN dollar := TRUE
    ELSIF (f[i] = "#") & dot THEN INC(decimals)
    END
  END;
  neg := x < 0.0; x := ABS(x);
  scale := 1.0;
  FOR i := 1 TO decimals DO scale := scale * 10.0 END;
  q := Int(x * scale + 0.5);
  ip := Int(q / scale); fp := q - ip * scale;
  (* chiffres de la partie entière, à l'envers *)
  n := 0; d[0] := 0X;
  REPEAT
    k := FLOOR(ip - Int(ip / 10.0) * 10.0);
    IF comma & (n > 0) & (n MOD 3 = 0) THEN AddChar(d, ",") END;
    AddChar(d, CHR(ORD("0") + k));
    ip := Int(ip / 10.0); INC(n)
  UNTIL (ip < 1.0) OR (n > 20);
  t[0] := 0X;
  IF neg THEN AddChar(t, "-") ELSIF plus THEN AddChar(t, "+") END;
  IF dollar THEN AddChar(t, "$") END;
  FOR i := SLen(d) - 1 TO 0 BY -1 DO AddChar(t, d[i]) END;
  IF dot THEN
    AddChar(t, ".");
    FOR i := 1 TO decimals DO
      scale := scale / 10.0;
      k := FLOOR(Int(fp / scale));
      fp := fp - FLT(k) * scale;
      AddChar(t, CHR(ORD("0") + k))
    END
  END;
  lead := width - SLen(t);
  IF lead < 0 THEN AddChar(out, "%") END;
  FOR i := 1 TO lead DO AddChar(out, " ") END;
  Append(out, t)
END FormatNum;

(* Copie le texte fixe du format jusqu'au prochain champ. *)
PROCEDURE NextField(f: String; VAR i: INTEGER; VAR field: String; VAR out: String): BOOLEAN;
VAR found: BOOLEAN; j: INTEGER;
BEGIN
  found := FALSE; field[0] := 0X;
  WHILE ~found & (f[i] # 0X) DO
    IF (f[i] = "!") OR (f[i] = "&") THEN
      AddChar(field, f[i]); INC(i); found := TRUE
    ELSIF f[i] = "\" THEN
      j := i + 1;
      WHILE f[j] = " " DO INC(j) END;
      IF f[j] = "\" THEN
        Sub(f, i, j - i + 1, field); i := j + 1; found := TRUE
      ELSE AddChar(out, f[i]); INC(i)
      END
    ELSIF (f[i] = "#") OR (f[i] = "+") & (f[i + 1] = "#") OR
          (f[i] = "$") & (f[i + 1] = "$") OR (f[i] = ".") & (f[i + 1] = "#") THEN
      AddChar(field, f[i]); INC(i);
      WHILE (f[i] = "#") OR (f[i] = ".") OR (f[i] = ",") OR (f[i] = "$") DO
        AddChar(field, f[i]); INC(i)
      END;
      found := TRUE
    ELSE AddChar(out, f[i]); INC(i)
    END
  END
  RETURN found
END NextField;

PROCEDURE PrintUsing(dev: INTEGER);
VAR
  f, field, out: String;
  i, k: INTEGER;
  v: Value;
  ok, more, newline: BOOLEAN;
BEGIN
  EvalStr(f); Expect(";");
  i := 0; newline := TRUE; more := TRUE;
  WHILE more & (err = 0) DO
    evalExpr(v);
    out[0] := 0X;
    ok := NextField(f, i, field, out);
    IF ~ok THEN
      (* le format recommence depuis le début *)
      i := 0; ok := NextField(f, i, field, out)
    END;
    IF ~ok THEN Error(5)
    ELSIF (field[0] = "!") OR (field[0] = "&") OR (field[0] = "\") THEN
      IF ~v.isStr THEN Error(13)
      ELSIF field[0] = "!" THEN AddChar(out, v.s[0])
      ELSIF field[0] = "&" THEN Append(out, v.s)
      ELSE
        FOR k := 0 TO SLen(field) - 1 DO
          IF k < SLen(v.s) THEN AddChar(out, v.s[k]) ELSE AddChar(out, " ") END
        END
      END
    ELSIF v.isStr THEN Error(13)
    ELSE FormatNum(field, v.n, out)
    END;
    Emit(dev, out);
    more := Accept(";") OR Accept(",");
    IF more & AtEnd() THEN more := FALSE; newline := FALSE END
  END;
  (* texte fixe restant avant le champ suivant *)
  out[0] := 0X;
  ok := NextField(f, i, field, out);
  Emit(dev, out);
  IF newline THEN EmitLn(dev) END
END PrintUsing;

PROCEDURE DoPrint;
VAR dev, n, col: INTEGER; v: Value; newline, using: BOOLEAN; s: String; c: CHAR;
BEGIN
  dev := 0; newline := TRUE; using := FALSE;
  IF Accept("#") THEN
    dev := FileNumber("O");
    IF ~AtEnd() THEN Expect(",") END
  END;
  WHILE (err = 0) & ~using & ~AtEnd() DO
    c := Peek();
    IF Match("USING") THEN PrintUsing(dev); using := TRUE
    ELSIF c = ";" THEN INC(pos); newline := FALSE
    ELSIF c = "," THEN
      INC(pos); newline := FALSE;
      col := (ColumnOf(dev) DIV 14 + 1) * 14;
      IF col >= 70 THEN EmitLn(dev) ELSE PadTo(dev, col) END
    ELSIF Match("TAB(") THEN
      n := EvalInt(); Expect(")"); newline := FALSE;
      IF n < 1 THEN n := 1 END;
      n := (n - 1) MOD 80;
      IF ColumnOf(dev) > n THEN EmitLn(dev) END;
      PadTo(dev, n)
    ELSIF Match("SPC(") THEN
      n := EvalInt(); Expect(")"); newline := FALSE;
      IF n > 0 THEN PadTo(dev, ColumnOf(dev) + n MOD 80) END
    ELSE
      newline := TRUE;
      evalExpr(v);
      IF v.isStr THEN Emit(dev, v.s)
      ELSE
        NumStr(v.n, v.dbl, s);
        IF v.n >= 0.0 THEN Emit(dev, " ") END;
        Emit(dev, s); Emit(dev, " ")
      END
    END
  END;
  IF newline & ~using THEN EmitLn(dev) END
END DoPrint;

PROCEDURE DoWrite;
VAR dev: INTEGER; v: Value; s: String; more: BOOLEAN;
BEGIN
  dev := 0;
  IF Accept("#") THEN dev := FileNumber("O"); Expect(",") END;
  more := ~AtEnd();
  WHILE more & (err = 0) DO
    evalExpr(v);
    IF v.isStr THEN
      s[0] := 22X; s[1] := 0X;
      Emit(dev, s); Emit(dev, v.s); Emit(dev, s)
    ELSE NumStr(v.n, v.dbl, s); Emit(dev, s)
    END;
    more := Accept(",") OR Accept(";");
    IF more THEN Emit(dev, ",") END
  END;
  EmitLn(dev)
END DoWrite;

(* ------------------------------ INPUT / DATA ------------------------------ *)

(* Extrait le champ suivant d'une ligne saisie ou d'une ligne DATA. *)
PROCEDURE Field(s: ARRAY OF CHAR; VAR i: INTEGER; VAR d: String; data: BOOLEAN);
VAR n: INTEGER;
BEGIN
  d[0] := 0X;
  WHILE s[i] = " " DO INC(i) END;
  IF s[i] = 22X THEN
    INC(i);
    WHILE (s[i] # 0X) & (s[i] # 22X) DO AddChar(d, s[i]); INC(i) END;
    IF s[i] = 22X THEN INC(i) END;
    WHILE s[i] = " " DO INC(i) END
  ELSE
    WHILE (s[i] # 0X) & (s[i] # ",") & (~data OR (s[i] # ":")) DO AddChar(d, s[i]); INC(i) END;
    n := SLen(d);
    WHILE (n > 0) & (d[n - 1] = " ") DO DEC(n); d[n] := 0X END
  END
END Field;

PROCEDURE ReadFileField(n: INTEGER; VAR d: String; whole: BOOLEAN);
VAR c: CHAR; quoted, done: BOOLEAN;
BEGIN
  d[0] := 0X; quoted := FALSE; done := FALSE;
  IF FileEof(n) THEN Error(62)
  ELSE
    FileGet(n, c);
    IF ~whole THEN
      WHILE (c = " ") OR (c = 0DX) OR (c = 0AX) DO FileGet(n, c) END;
      IF c = 22X THEN quoted := TRUE; FileGet(n, c) END
    END;
    WHILE ~done DO
      IF (c = 0X) OR (c = 0AX) & ~quoted THEN done := TRUE
      ELSIF quoted & (c = 22X) THEN
        (* consomme le séparateur qui suit la chaîne *)
        REPEAT FileGet(n, c) UNTIL c # " ";
        IF c = 0DX THEN FileGet(n, c) END;
        done := TRUE
      ELSIF ~quoted & ~whole & (c = ",") THEN done := TRUE
      ELSE
        IF c # 0DX THEN AddChar(d, c) END;
        FileGet(n, c)
      END
    END
  END
END ReadFileField;

PROCEDURE FileInput(isLine: BOOLEAN);
VAR n, ref: INTEGER; k: Name; s: String;
BEGIN
  n := FileNumber("I"); Expect(",");
  REPEAT
    ref := VarRef(k);
    IF err = 0 THEN
      ReadFileField(n, s, isLine);
      IF err = 0 THEN
        IF ~StoreText(ref, Suffix(k), s) THEN Error(13) END
      END
    END
  UNTIL ~Accept(",")
END FileInput;

PROCEDURE DoInput(isLine: BOOLEAN);
VAR
  prompt, line, d: String;
  k: Name;
  c: CHAR;
  i, ref, start: INTEGER;
  question, ok, more: BOOLEAN;
BEGIN
  IF Accept("#") THEN FileInput(isLine)
  ELSE
    c := Peek();
    IF c = ";" THEN INC(pos) END;
    prompt[0] := 0X; question := ~isLine;
    IF Peek() = 22X THEN
      INC(pos);
      WHILE (buf[pos] # 0X) & (buf[pos] # 22X) DO AddChar(prompt, buf[pos]); INC(pos) END;
      IF buf[pos] = 22X THEN INC(pos) END;
      IF Accept(",") THEN question := FALSE ELSE Expect(";") END
    END;
    start := pos;
    REPEAT
      pos := start; ok := TRUE;
      Print(prompt);
      IF question THEN Print("? ") END;
      ReadLine(line);
      i := 0;
      IF quit THEN Error(62) END;
      IF isLine THEN
        ref := VarRef(k);
        IF Suffix(k) # "$" THEN Error(13) END;
        StoreString(ref, "$", line)
      ELSE
        REPEAT
          ref := VarRef(k);
          more := Accept(",");
          IF err = 0 THEN
            Field(line, i, d, FALSE);
            ok := StoreText(ref, Suffix(k), d);
            IF more THEN
              IF line[i] = "," THEN INC(i) ELSE ok := FALSE END
            ELSE ok := ok & (line[i] = 0X)
            END
          END
        UNTIL ~more OR ~ok OR (err # 0)
      END;
      IF ~ok & (err = 0) THEN PrintLn("?Recommencez depuis le début") END
    UNTIL ok OR (err # 0)
  END
END DoInput;

(* Place (dataLine, dataPos) sur le prochain élément DATA. *)
PROCEDURE NextData(): BOOLEAN;
VAR w: Name; found: BOOLEAN;
BEGIN
  found := inData;
  WHILE ~found & (dataLine < nLines) DO
    IF NextWord(lines[dataLine].text, dataPos, w) THEN found := w = "DATA"
    ELSE INC(dataLine); dataPos := 0
    END
  END
  RETURN found
END NextData;

PROCEDURE DoRead;
VAR ref: INTEGER; k: Name; d: String;
BEGIN
  REPEAT
    ref := VarRef(k);
    IF err = 0 THEN
      IF ~NextData() THEN Error(4)
      ELSE
        Field(lines[dataLine].text, dataPos, d, TRUE);
        inData := lines[dataLine].text[dataPos] = ",";
        IF inData THEN INC(dataPos) END;
        IF ~StoreText(ref, Suffix(k), d) THEN SyntaxError END
      END
    END
  UNTIL ~Accept(",")
END DoRead;

(* ------------------------------ Sauts et boucles ------------------------------ *)

PROCEDURE LineNumber(): INTEGER;
VAR n: INTEGER;
BEGIN
  SkipSp;
  IF ~IsDigit(buf[pos]) THEN SyntaxError END;
  n := 0;
  WHILE IsDigit(buf[pos]) DO
    IF n <= 65529 THEN n := n * 10 + DigitVal(buf[pos]) END;
    INC(pos)
  END
  RETURN n
END LineNumber;

PROCEDURE Jump(num: INTEGER);
VAR i: INTEGER;
BEGIN
  IF err = 0 THEN
    IF FindLine(num, i) THEN
      SetLine(i); running := TRUE; freshStmt := TRUE
    ELSE Error(8)
    END
  END
END Jump;

PROCEDURE Gosub(num: INTEGER);
BEGIN
  IF gsp >= MaxGosub THEN Error(7)
  ELSE
    gosubs[gsp].line := cur; gosubs[gsp].pos := pos;
    gosubs[gsp].fsp := fsp; gosubs[gsp].wsp := wsp;
    INC(gsp);
    Jump(num)
  END
END Gosub;

PROCEDURE DoReturn;
BEGIN
  IF gsp = 0 THEN Error(3)
  ELSE
    DEC(gsp);
    fsp := gosubs[gsp].fsp; wsp := gosubs[gsp].wsp;
    IF Peek() # 0X THEN
      IF IsDigit(Peek()) THEN Jump(LineNumber()) ELSE SyntaxError END
    ELSE
      MoveTo(gosubs[gsp].line, gosubs[gsp].pos)
    END
  END
END DoReturn;

(* Cherche la fin du bloc open...close à partir de la position courante.
   En cas de succès, pos suit le mot close. *)
PROCEDURE ScanTo(open, close: ARRAY OF CHAR): BOOLEAN;
VAR w: Name; i, p, depth, saveLine, savePos: INTEGER; found, stop: BOOLEAN;
BEGIN
  saveLine := cur; savePos := pos;
  depth := 0; found := FALSE; stop := FALSE;
  WHILE ~found & ~stop DO
    i := pos;
    IF NextWord(buf, i, w) THEN
      pos := i;
      IF w = "DATA" THEN p := pos; SkipData(buf, p); pos := p
      ELSIF w = open THEN INC(depth)
      ELSIF w = close THEN
        IF depth = 0 THEN found := TRUE
        ELSE
          DEC(depth);
          (* NEXT J,I ferme plusieurs boucles *)
          IF close = "NEXT" THEN
            WHILE ~found & ~AtEnd() DO
              WHILE (buf[pos] # 0X) & (buf[pos] # ",") & (buf[pos] # ":") DO INC(pos) END;
              IF Accept(",") THEN
                IF depth = 0 THEN found := TRUE ELSE DEC(depth) END
              END
            END
          END
        END
      END
    ELSIF (cur >= 0) & (cur + 1 < nLines) THEN SetLine(cur + 1)
    ELSE stop := TRUE
    END
  END;
  IF ~found THEN MoveTo(saveLine, savePos) END
  RETURN found
END ScanTo;

PROCEDURE DoNext;
VAR k: Name; ref, i: INTEGER; more, done: BOOLEAN; x: LONGREAL;
BEGIN
  REPEAT
    more := FALSE;
    i := fsp - 1;
    IF ~AtEnd() THEN
      ref := VarRef(k);
      WHILE (i >= 0) & (fors[i].cell # ref) DO DEC(i) END
    END;
    IF err = 0 THEN
      IF i < 0 THEN Error(1)
      ELSE
        fsp := i + 1;
        ref := fors[i].cell;
        x := cells[ref].n + fors[i].step;
        cells[ref].n := x;
        IF fors[i].step >= 0.0 THEN done := x > fors[i].limit ELSE done := x < fors[i].limit END;
        IF done THEN
          DEC(fsp);
          more := Accept(",")
        ELSE
          MoveTo(fors[i].line, fors[i].pos)
        END
      END
    END
  UNTIL ~more
END DoNext;

PROCEDURE DoFor;
VAR k: Name; ref, i: INTEGER; v: Value; limit, step: LONGREAL; skip: BOOLEAN;
BEGIN
  ReadName(k);
  IF (err = 0) & (Suffix(k) = "$") THEN Error(13) END;
  IF err = 0 THEN
    i := FindSym(k, FALSE);
    IF i < 0 THEN i := NewSym(k, FALSE, 1) END;
    IF i >= 0 THEN
      ref := syms[i].base;
      Expect("="); evalExpr(v); Store(ref, Suffix(k), v);
      ExpectWord("TO"); limit := EvalNum();
      step := 1.0;
      IF Match("STEP") THEN step := EvalNum() END;
      IF err = 0 THEN
        (* une boucle relancée sur la même variable remplace l'ancienne *)
        i := 0;
        WHILE (i < fsp) & (fors[i].cell # ref) DO INC(i) END;
        fsp := i;
        IF step >= 0.0 THEN skip := cells[ref].n > limit ELSE skip := cells[ref].n < limit END;
        IF skip THEN
          IF ScanTo("FOR", "NEXT") THEN
            IF ~AtEnd() THEN
              ReadName(k);
              IF Accept(",") THEN DoNext END
            END
          ELSE Error(26)
          END
        ELSIF fsp >= MaxFor THEN Error(7)
        ELSE
          fors[fsp].cell := ref; fors[fsp].limit := limit; fors[fsp].step := step;
          fors[fsp].line := cur; fors[fsp].pos := pos;
          INC(fsp)
        END
      END
    END
  END
END DoFor;

PROCEDURE DoWhile;
VAR x: LONGREAL; line, p: INTEGER; top: BOOLEAN;
BEGIN
  line := stmtLine; p := stmtPos;
  x := EvalNum();
  IF err = 0 THEN
    top := FALSE;
    IF wsp > 0 THEN top := (whiles[wsp - 1].line = line) & (whiles[wsp - 1].pos = p) END;
    IF x # 0.0 THEN
      IF ~top THEN
        IF wsp >= MaxWhile THEN Error(7)
        ELSE whiles[wsp].line := line; whiles[wsp].pos := p; INC(wsp)
        END
      END
    ELSE
      IF top THEN DEC(wsp) END;
      IF ~ScanTo("WHILE", "WEND") THEN Error(29) END
    END
  END
END DoWhile;

PROCEDURE DoWend;
BEGIN
  IF wsp = 0 THEN Error(30)
  ELSE MoveTo(whiles[wsp - 1].line, whiles[wsp - 1].pos); freshStmt := TRUE
  END
END DoWend;

PROCEDURE DoIf;
VAR x: LONGREAL; w: Name; i, p, depth: INTEGER; found, more, b: BOOLEAN;
BEGIN
  x := EvalNum();
  b := Accept(",");
  IF Match("GOTO") THEN
    IF x # 0.0 THEN Jump(LineNumber()) END
  ELSE
    ExpectWord("THEN")
  END;
  IF (err = 0) & ~freshStmt THEN
    IF x = 0.0 THEN
      (* cherche le ELSE associé sur la même ligne *)
      depth := 0; found := FALSE; more := TRUE; i := pos;
      WHILE ~found & more DO
        more := NextWord(buf, i, w);
        IF more THEN
          IF w = "DATA" THEN p := i; SkipData(buf, p); i := p
          ELSIF w = "IF" THEN INC(depth)
          ELSIF w = "ELSE" THEN
            IF depth = 0 THEN found := TRUE ELSE DEC(depth) END
          END
        END
      END;
      IF found THEN pos := i ELSE pos := SLen(buf) END
    END;
    IF IsDigit(Peek()) THEN Jump(LineNumber())
    ELSIF Peek() # 0X THEN freshStmt := TRUE
    END
  END
END DoIf;

PROCEDURE DoOn;
VAR n, i, target, num: INTEGER; sub: BOOLEAN;
BEGIN
  IF Match("ERROR") THEN
    ExpectWord("GOTO");
    num := LineNumber();
    IF err = 0 THEN
      IF num = 0 THEN
        onErr := -1;
        IF inHandler THEN Error(errNum) END
      ELSIF FindLine(num, i) THEN onErr := num
      ELSE Error(8)
      END
    END
  ELSE
    n := EvalInt();
    sub := Match("GOSUB");
    IF ~sub THEN ExpectWord("GOTO") END;
    target := -1; i := 1;
    REPEAT
      num := LineNumber();
      IF i = n THEN target := num END;
      INC(i)
    UNTIL ~Accept(",");
    IF (err = 0) & (target >= 0) THEN
      IF sub THEN Gosub(target) ELSE Jump(target) END
    END
  END
END DoOn;

PROCEDURE DoResume;
VAR w: Name; i: INTEGER;
BEGIN
  IF ~inHandler THEN Error(20)
  ELSE
    inHandler := FALSE;
    IF Match("NEXT") THEN
      MoveTo(resLine, resPos);
      (* saute l'instruction fautive *)
      WHILE (buf[pos] # 0X) & (buf[pos] # ":") DO
        IF buf[pos] = 22X THEN
          INC(pos);
          WHILE (buf[pos] # 0X) & (buf[pos] # 22X) DO INC(pos) END
        END;
        IF buf[pos] # 0X THEN INC(pos) END
      END
    ELSIF IsDigit(Peek()) THEN
      i := LineNumber();
      IF i = 0 THEN MoveTo(resLine, resPos); freshStmt := TRUE ELSE Jump(i) END
    ELSE
      MoveTo(resLine, resPos); freshStmt := TRUE
    END
  END
END DoResume;

(* ------------------------------ Déclarations ------------------------------ *)

PROCEDURE DoLet;
VAR k: Name; ref: INTEGER; v: Value;
BEGIN
  ref := VarRef(k);
  Expect("=");
  IF err = 0 THEN evalExpr(v); Store(ref, Suffix(k), v) END
END DoLet;

PROCEDURE DoMid;
VAR k: Name; ref, start, len, i: INTEGER; v: Value; s: String;
BEGIN
  Expect("("); ref := VarRef(k); Expect(",");
  start := EvalInt(); len := MaxStr;
  IF Accept(",") THEN len := EvalInt() END;
  Expect(")"); Expect("="); EvalStr(s);
  IF (err = 0) & (Suffix(k) # "$") THEN Error(13) END;
  IF err = 0 THEN
    Load(ref, "$", v);
    IF (start < 1) OR (start > SLen(v.s)) THEN Error(5)
    ELSE
      i := 0;
      WHILE (i < len) & (i < SLen(s)) & (start - 1 + i < SLen(v.s)) DO
        v.s[start - 1 + i] := s[i]; INC(i)
      END;
      Store(ref, "$", v)
    END
  END
END DoMid;

PROCEDURE DoDim;
VAR k: Name; n, i: INTEGER; dim: ARRAY MaxDim OF INTEGER;
BEGIN
  REPEAT
    ReadName(k);
    IF ~Accept("[") THEN Expect("(") END;
    n := 0;
    REPEAT
      IF n < MaxDim THEN dim[n] := EvalInt(); INC(n) ELSE Error(9) END
    UNTIL ~Accept(",");
    IF ~Accept("]") THEN Expect(")") END;
    IF err = 0 THEN
      IF FindSym(k, TRUE) >= 0 THEN Error(10)
      ELSE i := MakeArray(k, n, dim)
      END
    END
  UNTIL ~Accept(",")
END DoDim;

PROCEDURE DoErase;
VAR k: Name; s, i, base, size: INTEGER;
BEGIN
  REPEAT
    ReadName(k);
    IF err = 0 THEN
      s := FindSym(k, TRUE);
      IF s < 0 THEN Error(5)
      ELSE
        base := syms[s].base; size := syms[s].size;
        FOR i := base TO nCells - size - 1 DO cells[i] := cells[i + size] END;
        DEC(nCells, size);
        FOR i := s TO nSyms - 2 DO
          syms[i] := syms[i + 1];
          DEC(syms[i].base, size)
        END;
        DEC(nSyms);
        (* les références des boucles FOR ont pu se déplacer *)
        FOR i := 0 TO fsp - 1 DO
          IF fors[i].cell > base THEN DEC(fors[i].cell, size) END
        END
      END
    END
  UNTIL ~Accept(",")
END DoErase;

PROCEDURE DoDefType(type: CHAR);
VAR a, b: CHAR; i: INTEGER;
BEGIN
  REPEAT
    a := Upper(Peek());
    IF ~IsLetter(a) THEN SyntaxError
    ELSE
      INC(pos); b := a;
      IF Accept("-") THEN
        b := Upper(Peek());
        IF IsLetter(b) THEN INC(pos) ELSE SyntaxError END
      END;
      IF err = 0 THEN
        FOR i := ORD(a) - ORD("A") TO ORD(b) - ORD("A") DO defType[i] := type END
      END
    END
  UNTIL ~Accept(",")
END DoDefType;

PROCEDURE DoDef;
VAR k: Name; i, f: INTEGER;
BEGIN
  IF ~MatchFn() THEN SyntaxError END;
  ReadName(k);
  IF cur < 0 THEN Error(12) END;
  IF err = 0 THEN
    f := -1;
    FOR i := 0 TO nFns - 1 DO
      IF fns[i].name = k THEN f := i END
    END;
    IF (f < 0) & (nFns < MaxFn) THEN f := nFns; INC(nFns) END;
    IF f < 0 THEN Error(7)
    ELSE
      fns[f].name := k; fns[f].line := cur; fns[f].pos := pos;
      (* saute la définition *)
      WHILE (buf[pos] # 0X) & (buf[pos] # ":") DO
        IF buf[pos] = 22X THEN
          INC(pos);
          WHILE (buf[pos] # 0X) & (buf[pos] # 22X) DO INC(pos) END
        END;
        IF buf[pos] # 0X THEN INC(pos) END
      END
    END
  END
END DoDef;

PROCEDURE DoSwap;
VAR a, b: Name; i, j: INTEGER; va, vb: Value;
BEGIN
  i := VarRef(a); Expect(","); j := VarRef(b);
  IF (err = 0) & (Suffix(a) # Suffix(b)) THEN Error(13) END;
  IF err = 0 THEN
    Load(i, Suffix(a), va); Load(j, Suffix(b), vb);
    Store(i, Suffix(a), vb); Store(j, Suffix(b), va)
  END
END DoSwap;

PROCEDURE DoRandomize;
VAR x: LONGREAL; s: String; i: INTEGER; dbl: BOOLEAN;
BEGIN
  IF AtEnd() THEN
    Print("Germe du générateur aléatoire (-32768 à 32767)? ");
    ReadLine(s); i := 0;
    IF s[0] = "-" THEN i := 1 END;
    IF ~ScanNum(s, i, x, dbl) THEN x := 0.0 END
  ELSE x := EvalNum()
  END;
  seed := Int(ABS(x));
  seed := seed - Int(seed / 16777216.0) * 16777216.0
END DoRandomize;

(* ------------------------------ Fichiers et programme ------------------------------ *)

PROCEDURE DoOpen;
VAR
  name, s: String;
  mode: CHAR;
  n: INTEGER;
  f: Files.File;
BEGIN
  EvalStr(s); mode := 0X; n := 0;
  IF Accept(",") THEN
    (* forme courte : OPEN "O",#1,"fichier" *)
    mode := Upper(s[0]);
    IF Accept("#") THEN END;
    n := EvalInt(); Expect(","); EvalStr(name)
  ELSE
    name := s;
    ExpectWord("FOR");
    IF Match("INPUT") THEN mode := "I"
    ELSIF Match("OUTPUT") THEN mode := "O"
    ELSIF Match("APPEND") THEN mode := "A"
    ELSE SyntaxError
    END;
    ExpectWord("AS");
    IF Accept("#") THEN END;
    n := EvalInt()
  END;
  IF err = 0 THEN
    IF (mode # "I") & (mode # "O") & (mode # "A") THEN Error(54)
    ELSIF (n < 1) OR (n > MaxFile) THEN Error(52)
    ELSIF files[n].mode # 0X THEN Error(55)
    ELSIF name[0] = 0X THEN Error(64)
    ELSE
      IF mode = "O" THEN f := Files.New(name)
      ELSE
        f := Files.Old(name);
        IF (f = NIL) & (mode = "A") THEN
          f := Files.New(name);
          IF f # NIL THEN Files.Register(f) END
        END
      END;
      IF f = NIL THEN
        IF mode = "I" THEN Error(53) ELSE Error(75) END
      ELSE
        files[n].mode := mode; files[n].f := f; files[n].col := 0;
        IF mode = "A" THEN Files.Set(files[n].r, f, Files.Length(f))
        ELSE Files.Set(files[n].r, f, 0)
        END
      END
    END
  END
END DoOpen;

PROCEDURE DoClose;
VAR n: INTEGER;
BEGIN
  IF AtEnd() THEN CloseAll
  ELSE
    REPEAT
      IF Accept("#") THEN END;
      n := EvalInt();
      IF err = 0 THEN
        IF (n < 1) OR (n > MaxFile) THEN Error(52) ELSE CloseFile(n) END
      END
    UNTIL ~Accept(",")
  END
END DoClose;

PROCEDURE ProgramName(VAR s: String);
VAR i: INTEGER; dot: BOOLEAN;
BEGIN
  dot := FALSE;
  FOR i := 0 TO SLen(s) - 1 DO
    IF s[i] = "." THEN dot := TRUE ELSIF s[i] = "/" THEN dot := FALSE END
  END;
  IF ~dot & (s[0] # 0X) THEN Append(s, ".BAS") END
END ProgramName;

PROCEDURE LoadProgram(name: String; merge: BOOLEAN);
VAR f: Files.File; r: Files.Rider; b: BYTE; line: String; n: INTEGER;
BEGIN
  ProgramName(name);
  IF name[0] = 0X THEN Error(64)
  ELSE
    f := Files.Old(name);
    IF f = NIL THEN Error(53)
    ELSE
      IF ~merge THEN NewProgram END;
      Files.Set(r, f, 0); n := 0;
      REPEAT
        Files.Read(r, b);
        IF r.eof OR (b = 10) THEN
          line[n] := 0X;
          IF (n > 0) & (err = 0) THEN
            IF ~NumberedLine(line) THEN Error(2) END
          END;
          n := 0
        ELSIF (b # 13) & (b # 26) & (n < MaxStr - 1) THEN
          line[n] := CHR(b); INC(n)
        END
      UNTIL r.eof;
      Files.Close(f)
    END
  END
END LoadProgram;

PROCEDURE SaveProgram(name: String);
VAR f: Files.File; r: Files.Rider; i: INTEGER; num: ARRAY 16 OF CHAR;
BEGIN
  ProgramName(name);
  IF name[0] = 0X THEN Error(64)
  ELSE
    f := Files.New(name);
    IF f = NIL THEN Error(75)
    ELSE
      Files.Set(r, f, 0);
      FOR i := 0 TO nLines - 1 DO
        IntStr(lines[i].num, num);
        FilePut(r, num); Files.Write(r, 32);
        FilePut(r, lines[i].text); Files.Write(r, 10)
      END;
      Files.Register(f);
      Files.Close(f)
    END
  END
END SaveProgram;

PROCEDURE ParseRange(VAR a, b: INTEGER);
BEGIN
  a := 0; b := 65535;
  IF IsDigit(Peek()) THEN a := LineNumber(); b := a END;
  IF Accept("-") THEN
    b := 65535;
    IF IsDigit(Peek()) THEN b := LineNumber() END
  END
END ParseRange;

PROCEDURE DoList;
VAR a, b, i: INTEGER;
BEGIN
  ParseRange(a, b);
  IF err = 0 THEN
    FOR i := 0 TO nLines - 1 DO
      IF (lines[i].num >= a) & (lines[i].num <= b) THEN
        PrintInt(lines[i].num); Print(" "); PrintLn(lines[i].text)
      END
    END
  END
END DoList;

PROCEDURE DoDelete;
VAR a, b, i, n: INTEGER;
BEGIN
  IF AtEnd() THEN Error(5)
  ELSE
    ParseRange(a, b);
    IF err = 0 THEN
      n := 0;
      FOR i := 0 TO nLines - 1 DO
        IF (lines[i].num < a) OR (lines[i].num > b) THEN lines[n] := lines[i]; INC(n) END
      END;
      IF n = nLines THEN Error(5) END;
      nLines := n; running := FALSE; contLine := -1
    END
  END
END DoDelete;

(* Récrit les numéros de ligne cités dans s selon la nouvelle numérotation. *)
PROCEDURE Renumber(VAR s: String; first, step, from: INTEGER);
VAR
  t: String;
  w: Name;
  num: ARRAY 16 OF CHAR;
  i, j, n, k, done: INTEGER;
  more, list: BOOLEAN;
BEGIN
  t[0] := 0X; i := 0; done := 0;
  WHILE NextWord(s, i, w) DO
    IF w = "DATA" THEN j := i; SkipData(s, j); i := j
    ELSIF (w = "GOTO") OR (w = "GOSUB") OR (w = "THEN") OR (w = "ELSE") OR
          (w = "RESTORE") OR (w = "RUN") OR (w = "RESUME") THEN
      list := TRUE;
      WHILE list DO
        WHILE s[i] = " " DO INC(i) END;
        IF IsDigit(s[i]) THEN
          WHILE done < i DO AddChar(t, s[done]); INC(done) END;
          n := 0;
          WHILE IsDigit(s[i]) DO
            IF n <= 65529 THEN n := n * 10 + DigitVal(s[i]) END;
            INC(i)
          END;
          IF (n >= from) & FindLine(n, k) THEN
            j := 0;
            WHILE (j < nLines) & (lines[j].num < from) DO INC(j) END;
            n := first + (k - j) * step
          END;
          IntStr(n, num); Append(t, num);
          done := i
        END;
        WHILE s[i] = " " DO INC(i) END;
        more := s[i] = ",";
        IF more THEN INC(i) END;
        list := more
      END
    END
  END;
  WHILE s[done] # 0X DO AddChar(t, s[done]); INC(done) END;
  s := t
END Renumber;

PROCEDURE DoRenum;
VAR first, step, from, i, j: INTEGER;
BEGIN
  first := 10; step := 10; from := 0;
  IF IsDigit(Peek()) THEN first := LineNumber() END;
  IF Accept(",") THEN
    IF IsDigit(Peek()) THEN from := LineNumber() END;
    IF Accept(",") THEN step := LineNumber() END
  END;
  j := 0;
  WHILE (j < nLines) & (lines[j].num < from) DO INC(j) END;
  IF (err = 0) & (j < nLines) THEN
    IF (step <= 0) OR (first + (nLines - 1 - j) * step > 65529) THEN Error(5)
    ELSIF (j > 0) & (lines[j - 1].num >= first) THEN Error(5)
    ELSE
      (* les références sont récrites avant de changer les numéros *)
      FOR i := 0 TO nLines - 1 DO Renumber(lines[i].text, first, step, from) END;
      FOR i := j TO nLines - 1 DO lines[i].num := first + (i - j) * step END;
      running := FALSE; contLine := -1
    END
  END
END DoRenum;

PROCEDURE DoRun;
VAR name: String; num, i: INTEGER;
BEGIN
  num := -1; i := 0;
  IF Peek() = 22X THEN
    EvalStr(name);
    IF err = 0 THEN LoadProgram(name, FALSE) END
  ELSIF IsDigit(Peek()) THEN num := LineNumber()
  END;
  IF err = 0 THEN
    ClearVars;
    IF num >= 0 THEN Jump(num)
    ELSIF nLines > 0 THEN
      SetLine(0); running := TRUE; freshStmt := TRUE
    ELSE running := FALSE; pos := SLen(buf)
    END
  END
END DoRun;

PROCEDURE DoColor;
VAR f, b: INTEGER;

  PROCEDURE Code(c, base: INTEGER): INTEGER;
  VAR k: INTEGER;
  BEGIN
    (* l'ordre des couleurs PC diffère de celui des codes ANSI *)
    k := c MOD 8;
    IF k = 1 THEN k := 4
    ELSIF k = 4 THEN k := 1
    ELSIF k = 3 THEN k := 6
    ELSIF k = 6 THEN k := 3
    END;
    IF c >= 8 THEN INC(k, 60) END
    RETURN base + k
  END Code;

BEGIN
  IF Peek() # "," THEN
    f := EvalInt();
    IF (err = 0) & (f >= 0) THEN Ansi(Code(f MOD 16, 30), -1, "m") END
  END;
  IF Accept(",") THEN
    b := EvalInt();
    IF (err = 0) & (b >= 0) THEN Ansi(Code(b MOD 8, 40), -1, "m") END
  END
END DoColor;

PROCEDURE DoLocate;
VAR row, col: INTEGER;
BEGIN
  row := 1; col := 1;
  IF Peek() # "," THEN row := EvalInt() END;
  IF Accept(",") THEN col := EvalInt() END;
  IF (err = 0) & ((row < 1) OR (col < 1)) THEN Error(5) END;
  IF err = 0 THEN Ansi(row, col, "H"); column := col - 1 END
END DoLocate;

PROCEDURE Help;
BEGIN
  PrintLn("GWBASIC : Cette commande permet de lancer l'interpréteur de GWBASIC.");
  NewLine;
  PrintLn("Syntaxe : gwbasic [fichier]");
  NewLine;
  PrintLn(" fichier   Ce paramètre permet d'indiquer le nom du fichier BASIC.")
END Help;

(* ------------------------------ Exécution ------------------------------ *)

PROCEDURE Stop;
BEGIN
  IF cur >= 0 THEN contLine := cur; contPos := pos END;
  running := FALSE; pos := SLen(buf)
END Stop;

PROCEDURE Statement;
VAR s, t: String; i, n, res: INTEGER; c: CHAR;
BEGIN
  c := Peek();
  IF c = "?" THEN INC(pos); DoPrint
  ELSIF c = 27X THEN pos := SLen(buf)
  ELSIF Match("PRINT") THEN DoPrint
  ELSIF Match("IF") THEN DoIf
  ELSIF Match("FOR") THEN DoFor
  ELSIF Match("NEXT") THEN DoNext
  ELSIF Match("GOTO") THEN Jump(LineNumber())
  ELSIF Match("GOSUB") THEN
    n := LineNumber();
    IF err = 0 THEN Gosub(n) END
  ELSIF Match("RETURN") THEN DoReturn
  ELSIF Match("LET") THEN DoLet
  ELSIF Match("WHILE") THEN DoWhile
  ELSIF Match("WEND") THEN DoWend
  ELSIF Match("ON") THEN DoOn
  ELSIF Match("LINE") THEN
    IF Match("INPUT") THEN DoInput(TRUE) ELSE Error(73) END
  ELSIF Match("INPUT") THEN DoInput(FALSE)
  ELSIF Match("DATA") THEN
    i := pos; SkipData(buf, i); pos := i
  ELSIF Match("READ") THEN DoRead
  ELSIF Match("RESTORE") THEN
    n := 0; dataLine := 0;
    IF IsDigit(Peek()) THEN
      n := LineNumber();
      IF ~FindLine(n, dataLine) THEN Error(8) END
    END;
    dataPos := 0; inData := FALSE
  ELSIF Match("REM") THEN pos := SLen(buf)
  ELSIF Match("DIM") THEN DoDim
  ELSIF Match("ERASE") THEN DoErase
  ELSIF Match("DEFINT") THEN DoDefType("%")
  ELSIF Match("DEFSNG") THEN DoDefType("!")
  ELSIF Match("DEFDBL") THEN DoDefType("#")
  ELSIF Match("DEFSTR") THEN DoDefType("$")
  ELSIF Match("DEF") THEN DoDef
  ELSIF Match("SWAP") THEN DoSwap
  ELSIF Match("MID$") THEN DoMid
  ELSIF Match("RANDOMIZE") THEN DoRandomize
  ELSIF Match("OPTION") THEN
    ExpectWord("BASE"); n := EvalInt();
    IF (err = 0) & (n # 0) & (n # 1) THEN Error(5) END;
    IF err = 0 THEN optBase := n END
  ELSIF Match("END") THEN CloseAll; Stop
  ELSIF Match("STOP") THEN
    IF cur >= 0 THEN
      Print("Interrompu à la ligne "); PrintInt(lines[cur].num); NewLine
    END;
    Stop
  ELSIF Match("CONT") THEN
    IF contLine < 0 THEN Error(17)
    ELSE MoveTo(contLine, contPos); running := TRUE
    END
  ELSIF Match("RUN") THEN DoRun
  ELSIF Match("LIST") THEN DoList
  ELSIF Match("NEW") THEN NewProgram; running := FALSE; pos := SLen(buf)
  ELSIF Match("CLEAR") OR Match("CLR") THEN pos := SLen(buf); ClearVars
  ELSIF Match("DELETE") THEN DoDelete
  ELSIF Match("RENUM") THEN DoRenum
  ELSIF Match("LOAD") THEN
    EvalStr(s);
    IF err = 0 THEN
      running := FALSE; LoadProgram(s, FALSE);
      pos := SLen(buf);
      IF cur >= 0 THEN SetLine(-1); pos := SLen(buf) END
    END
  ELSIF Match("MERGE") THEN
    EvalStr(s);
    IF err = 0 THEN
      running := FALSE; LoadProgram(s, TRUE); contLine := -1;
      SetLine(-1); pos := SLen(buf)
    END
  ELSIF Match("SAVE") THEN
    EvalStr(s);
    IF err = 0 THEN SaveProgram(s) END
  ELSIF Match("OPEN") THEN DoOpen
  ELSIF Match("CLOSE") OR Match("RESET") THEN DoClose
  ELSIF Match("WRITE") THEN DoWrite
  ELSIF Match("KILL") THEN
    EvalStr(s);
    IF err = 0 THEN
      Files.Delete(s, res);
      IF res # 0 THEN Error(53) END
    END
  ELSIF Match("NAME") THEN
    EvalStr(s); ExpectWord("AS"); EvalStr(t);
    IF err = 0 THEN
      Files.Rename(s, t, res);
      IF res > 1 THEN Error(53) END
    END
  ELSIF Match("CLS") THEN
    Out.Char(1BX); Print("[2J"); Ansi(1, 1, "H"); column := 0
  ELSIF Match("COLOR") THEN DoColor
  ELSIF Match("LOCATE") THEN DoLocate
  ELSIF Match("BEEP") THEN Out.Char(7X)
  ELSIF Match("WIDTH") THEN n := EvalInt()
  ELSIF Match("KEY") THEN
    IF Match("OFF") OR Match("ON") THEN ELSE Error(73) END
  ELSIF Match("SCREEN") THEN
    n := EvalInt();
    IF (err = 0) & (n # 0) THEN Error(73) END
  ELSIF Match("TRON") THEN trace := TRUE
  ELSIF Match("TROFF") THEN trace := FALSE
  ELSIF Match("RESUME") THEN DoResume
  ELSIF Match("ERROR") THEN
    n := EvalInt();
    IF (err = 0) & ((n < 1) OR (n > 255)) THEN Error(5) END;
    Error(n)
  ELSIF Match("SYSTEM") THEN quit := TRUE; running := FALSE; pos := SLen(buf)
  ELSIF Match("HELP") THEN Help
  ELSIF Match("PSET") OR Match("PRESET") OR Match("CIRCLE") OR Match("DRAW") OR
        Match("PAINT") OR Match("PLAY") OR Match("SOUND") OR Match("VIEW") OR
        Match("WINDOW") OR Match("PALETTE") OR Match("SHELL") OR Match("FILES") OR
        Match("POKE") OR Match("OUT") OR Match("WAIT") OR Match("CALL") OR
        Match("CHAIN") OR Match("COMMON") OR Match("LPRINT") OR Match("LLIST") OR
        Match("AUTO") OR Match("EDIT") OR Match("FIELD") OR Match("GET") OR
        Match("PUT") OR Match("BLOAD") OR Match("BSAVE") OR Match("CHDIR") OR
        Match("MKDIR") OR Match("RMDIR") THEN
    Error(73)
  ELSIF IsLetter(c) THEN DoLet
  ELSE SyntaxError
  END
END Statement;

PROCEDURE ReportError;
VAR s: String; i: INTEGER;
BEGIN
  errNum := err;
  IF stmtLine >= 0 THEN errLine := lines[stmtLine].num ELSE errLine := 65535 END;
  IF (onErr >= 0) & ~inHandler & (stmtLine >= 0) & FindLine(onErr, i) THEN
    err := 0; inHandler := TRUE;
    resLine := stmtLine; resPos := stmtPos;
    SetLine(i); freshStmt := TRUE
  ELSE
    ErrText(err, s);
    IF column > 0 THEN NewLine END;
    Print(s);
    IF stmtLine >= 0 THEN
      Print(" à la ligne "); PrintInt(errLine);
      contLine := stmtLine; contPos := stmtPos
    END;
    NewLine;
    err := 0; running := FALSE; inHandler := FALSE
  END
END ReportError;

(* Exécute à partir de la position courante. *)
PROCEDURE Execute;
VAR done: BOOLEAN; c: CHAR; save: INTEGER;
BEGIN
  done := FALSE; traced := -1;
  WHILE ~done & ~quit DO
    WHILE (Peek() = ":") DO INC(pos) END;
    IF Peek() = 0X THEN
      IF (cur >= 0) & (cur + 1 < nLines) THEN
        SetLine(cur + 1)
      ELSE
        IF (cur >= 0) & inHandler THEN
          err := 19; ReportError
        END;
        done := TRUE
      END
    ELSE
      save := pos;
      IF Match("ELSE") THEN pos := SLen(buf)
      ELSE
        pos := save;
        stmtLine := cur; stmtPos := pos;
        freshStmt := FALSE;
        IF trace & (cur >= 0) & (cur # traced) THEN
          Print("["); PrintInt(lines[cur].num); Print("]")
        END;
        traced := cur;
        Statement;
        IF (err = 0) & ~freshStmt & ~AtEnd() THEN SyntaxError END;
        IF err # 0 THEN
          ReportError;
          done := ~inHandler
        ELSE
          c := Peek();
          IF c = 27X THEN pos := SLen(buf) END;
          (* END, STOP, NEW... arrêtent le programme *)
          done := ~running & (cur >= 0)
        END
      END
    END
  END;
  running := FALSE
END Execute;

PROCEDURE ProcessLine(s: String);
BEGIN
  err := 0; stmtLine := -1; inHandler := FALSE;
  IF NumberedLine(s) THEN
    (* modifier le programme invalide les positions mémorisées *)
    fsp := 0; gsp := 0; wsp := 0; contLine := -1; nFns := 0;
    inData := FALSE; dataLine := 0; dataPos := 0;
    IF err # 0 THEN ReportError END
  ELSE
    direct := s;
    SetLine(-1);
    IF Peek() # 0X THEN
      Execute;
      IF ~quit THEN
        IF column > 0 THEN NewLine END;
        PrintLn("Ok")
      END
    END
  END
END ProcessLine;

PROCEDURE Main;
VAR s: String;
BEGIN
  nLines := 0; quit := FALSE; trace := FALSE; running := FALSE;
  column := 0; seed := 327680.0; err := 0;
  direct[0] := 0X; buf[0] := 0X; cur := -1; pos := 0; stmtLine := -1;
  ClearVars;
  s[0] := 0X;
  IF Args.Count() > 1 THEN Args.Get(1, s) END;
  IF (s = "/?") OR (s = "--help") OR (s = "-h") THEN Help
  ELSE
    PrintLn("GW-BASIC Clone 0.83 - Clone Oberon de corail, MS-DOS-0, GWBASIC-0");
    PrintLn("Licence libre et open source MIT 2021, 2022, 2024, 2026");
    PrintLn("Écrit par Sylvain Maltais");
    PrintInt(MaxCell); PrintLn(" variables libres");
    IF s[0] # 0X THEN
      LoadProgram(s, FALSE);
      IF err # 0 THEN ReportError
      ELSE ProcessLine("RUN")
      END
    ELSE PrintLn("Ok")
    END;
    WHILE ~quit DO
      ReadLine(s);
      IF ~quit THEN ProcessLine(s) END
    END;
    CloseAll
  END
END Main;

BEGIN
  evalExpr := Imp;
  Main
END gwbasic.
