# corail-DarkOliveGreen
corail-DarkOliveGreen est un suite d'utilitaires écrit en Oberon

## Commandes

| Commande | Description |
|----------|-------------|
| `gwbasic.ob` | Interpréteur GW-BASIC en mode texte, clone de [GWBASIC.PAS](https://github.com/gladir/corail/blob/master/GWBASIC.PAS) du projet Corail |

## Compilation

Chaque commande tient dans un seul fichier et n'utilise que les modules intégrés au compilateur
[OBERONC](https://github.com/gladir/OS2-0/blob/main/OBERONC.PAS) du projet OS2-0.

OS/2 (cible par défaut) :

```bash
OBERONC gwbasic.ob
```

Windows 32 bits :

```bash
OBERONC /T:WIN gwbasic.ob
```

La cible MS-DOS (`/T:DOS`) refuse les tableaux de plus de 64 Ko : il faut d'abord réduire les
constantes `MaxSym` et `MaxCell` au début de `gwbasic.ob` (par exemple à 100 et 1000).

## GWBASIC

```
gwbasic [fichier]
```

Sans paramètre, l'interpréteur attend les commandes. Avec un nom de fichier (l'extension `.BAS`
est ajoutée au besoin), le programme est chargé puis exécuté. `SYSTEM` quitte l'interpréteur.

```basic
10 FOR I=1 TO 5
20 PRINT "Bonjour";I
30 NEXT I
RUN
```

### Ce qui est pris en charge

- **Programme** : `LIST`, `RUN`, `NEW`, `LOAD`, `SAVE`, `MERGE`, `DELETE`, `RENUM`, `CONT`, `CLEAR`, `TRON`, `TROFF`, `HELP`
- **Instructions** : `LET`, `IF/THEN/ELSE`, `FOR/NEXT`, `WHILE/WEND`, `GOTO`, `GOSUB/RETURN`, `ON ... GOTO/GOSUB`, `END`, `STOP`, `REM`
- **Données** : `DIM`, `ERASE`, `OPTION BASE`, `DATA/READ/RESTORE`, `SWAP`, `DEFINT/DEFSNG/DEFDBL/DEFSTR`, `DEF FN`, `RANDOMIZE`
- **Erreurs** : `ON ERROR GOTO`, `RESUME`, `ERROR`, `ERR`, `ERL`
- **Console** : `PRINT`, `PRINT USING`, `WRITE`, `INPUT`, `LINE INPUT`, `CLS`, `COLOR`, `LOCATE`, `BEEP`, `KEY ON/OFF/LIST`, `KEY n,"texte"` (couleurs, curseur et barre des touches par séquences ANSI)
- **Fichiers séquentiels** : `OPEN`, `CLOSE`, `PRINT #`, `WRITE #`, `INPUT #`, `LINE INPUT #`, `EOF`, `LOF`, `KILL`, `NAME`
- **Fonctions** : `ABS`, `ASC`, `ATN`, `CDBL`, `CHR$`, `CINT`, `COS`, `CSNG`, `EXP`, `FIX`, `FRE`, `HEX$`, `INSTR`, `INT`, `LEFT$`, `LEN`, `LOG`, `LTRIM$`, `MID$`, `OCT$`, `POS`, `RIGHT$`, `RND`, `RTRIM$`, `SGN`, `SIN`, `SPACE$`, `SPC`, `SQR`, `STR$`, `STRING$`, `TAB`, `TAN`, `TRIM$`, `VAL`

### Différences avec GWBASIC.PAS

- Mode texte seulement : le graphisme, le son, `PEEK/POKE`, les fichiers à accès direct et
  l'accès au système (`SHELL`, `FILES`, etc.) ne sont pas offerts. La plupart de ces instructions
  affichent `Fonction avancée`.
- `INKEY$`, `DATE$`, `TIME$`, `TIMER`, `AUTO` et `EDIT` ne sont pas offerts.
- La barre des 10 touches de fonction s'affiche sur la ligne 25, mais appuyer sur F1 à F10
  n'insère pas le texte.
- Les mots réservés doivent être séparés des noms de variables (`FOR I=1 TO 3`, pas `FORI=1TO3`).
- Une chaîne ne peut pas contenir `CHR$(0)`.

## Licence

Voir le fichier [LICENSE](LICENSE).
