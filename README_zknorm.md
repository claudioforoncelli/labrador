# zknorm dans labrador : compiler et lancer les tests

Fichiers : `zknorm.h`, `zknorm.c`, `test_zknorm.c`, `zk_common.h`, `zk_common.c` (partie commune avec zk-agg'), `Makefile` (avec la règle `test_zknorm`).

Labrador utilise des instructions **AVX-512** (`__m512i` dans `data.h`, `poly.c`, `polx.c`, `jlproj.c`...).
Il n'y a pas de version sans AVX-512 : sur une machine sans, on compile pour une cible AVX-512 et on lance
le binaire dans un émulateur (Intel SDE).

Tous les blocs ci-dessous sont à copier-coller dans le terminal, depuis le dossier qui contient le `Makefile`
de labrador.

---

## 0. Mise en place (une seule fois)

```bash
unzip labrador.zip
cd labrador            # ou le dossier qui contient le Makefile
cp /chemin/vers/zknorm.h /chemin/vers/zknorm.c /chemin/vers/test_zknorm.c /chemin/vers/zk_common.h /chemin/vers/zk_common.c .
cp /chemin/vers/Makefile .     # Makefile avec la règle test_zknorm
```

## 1. Ma machine a-t-elle AVX-512 ?

```bash
# Linux
grep -o 'avx512[a-z]*' /proc/cpuinfo | sort -u
```

```bash
# macOS (Intel)
sysctl -a | grep -i avx512
```

Si la commande affiche `avx512f` (et d'autres `avx512...`) : section 2. Sinon : section 3.

---

## 2. AVEC AVX-512 (exécution native)

### 2a. avec clang (compilateur du Makefile)

```bash
make test_zknorm && ./test_zknorm
```

### 2b. avec gcc

```bash
make -B CC=gcc CFLAGS="-std=gnu2x -O2 -march=native -fwrapv -DNDEBUG -Wno-unused-function -Wno-array-bounds" test_zknorm && ./test_zknorm
```

### 2c. sans le Makefile (une seule commande)

```bash
gcc -std=gnu2x -O2 -march=native -fwrapv -DNDEBUG -Wno-unused-function -Wno-array-bounds test_zknorm.c zknorm.c zk_common.c labrador_core.c labrador.c timing.c test_proofsystem_setup.c test_constraints_setup.c proofsystem.c constraints.c comkey.c data.c polx.c poly.c polz.c aesctr.c randombytes.c fips202.c ntt.c jlproj.c gaussian.c rejection.c -o test_zknorm -lm && ./test_zknorm
```

### 2d. mode debug (asserts actifs + ASan/UBSan)

```bash
gcc -std=gnu2x -O1 -g -march=native -fwrapv -fsanitize=address,undefined -fno-sanitize=alignment -Wno-unused-function -Wno-array-bounds test_zknorm.c zknorm.c zk_common.c labrador_core.c labrador.c timing.c test_proofsystem_setup.c test_constraints_setup.c proofsystem.c constraints.c comkey.c data.c polx.c poly.c polz.c aesctr.c randombytes.c fips202.c ntt.c jlproj.c gaussian.c rejection.c -o test_zknorm_dbg -lm && ./test_zknorm_dbg
```

---

## 3. SANS AVX-512 (émulation avec Intel SDE)

Limites : Intel SDE existe pour **Linux et Windows x86-64** uniquement. Ça ne marche pas sur Mac Apple Silicon.
L'émulation est beaucoup plus lente que le natif.

### 3a. Installer SDE (une seule fois)

Télécharger « Intel Software Development Emulator » (archive Linux `sde-external-...-lin.tar.xz`) depuis le
site d'Intel (recherche web : *Intel SDE download*), puis :

```bash
mkdir -p ~/sde
tar -xf ~/Téléchargements/sde-external-*-lin.tar.xz -C ~/sde --strip-components=1
export PATH=$HOME/sde:$PATH
sde64 -version
```

(Pour garder le `PATH` dans les prochains terminaux : `echo 'export PATH=$HOME/sde:$PATH' >> ~/.bashrc`.)

### 3b. Compiler pour une cible AVX-512 (et NON `-march=native`)

Avec `-march=native` sur une machine sans AVX-512, le compilateur n'active pas les intrinsics AVX-512 et la
compilation échoue. On force donc la cible :

```bash
make -B CC=gcc CFLAGS="-std=gnu2x -O2 -march=icelake-server -fwrapv -DNDEBUG -Wno-unused-function -Wno-array-bounds" test_zknorm
sde64 -icx -- ./test_zknorm

```

Ou sans le Makefile :

```bash
gcc -std=gnu2x -O2 -march=skylake-avx512 -fwrapv -DNDEBUG -Wno-unused-function -Wno-array-bounds test_zknorm.c zknorm.c zk_common.c labrador_core.c labrador.c timing.c test_proofsystem_setup.c test_constraints_setup.c proofsystem.c constraints.c comkey.c data.c polx.c poly.c polz.c aesctr.c randombytes.c fips202.c ntt.c jlproj.c gaussian.c rejection.c -o test_zknorm -lm
```

Avec clang, remplacer `CC=gcc` par `CC=clang` (ou ne pas mettre `CC=`) et garder `-march=skylake-avx512`.

### 3c. Lancer dans l'émulateur

```bash
sde64 -skx -- ./test_zknorm
```

(`-skx` émule un Skylake-X, qui a AVX-512 F/BW/DQ/VL/CD. Si une instruction manque, essayer `-icx`.)

---

## 4. Résultat attendu

```
Bin_1 challenge ...
  [OK] entries in {-1,0,1}
  [OK] probas ~ (1/4,1/2,1/4)

Completeness, cheating z, chaining into LaBRADOR ...
  [OK] honest proof accepted, both new statements hold
  [OK] shape: +1 vector, +256 constant-term eqs, +1 commitment eq
  [OK] LaBRADOR accepts the zk-norm output
  (expected error below)
  [OK] changed z_3: new statement is false
...
ALL TESTS PASSED
```

Les lignes `ERROR in verify(): check of Zq constraints failed` sont normales :
elles viennent du test où l'on modifie z exprès.

Le programme renvoie 0 si tout passe, 1 sinon.

## 5. Dépannage

| Message | Cause | Solution |
|---|---|---|
| `Illegal instruction` | binaire AVX-512 lancé sur un CPU sans AVX-512 | section 3 (SDE) |
| erreurs `_mm512_...` / `__m512i` à la compilation | `-march=native` sans AVX-512 | utiliser `-march=skylake-avx512` |
| `clang: not found` / `/usr/bin/clang` | le Makefile fixe `CC = /usr/bin/clang` | ajouter `CC=gcc CFLAGS="..."` (2b) |
| `undefined reference to rqcnstset_init...` | `constraints.c` oublié dans la liste de sources | utiliser la commande complète (2c) |
| le binaire ne se reconstruit pas après changement de flags | `make` ne voit pas le changement | ajouter `-B` ou `rm -f test_zknorm` |
