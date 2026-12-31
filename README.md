# 매듭이론의 여섯 결론 · Lean 형식화

모든 자연수 `m ≥ 2`에 대해 `K = OrientedDoubleTwistEmbedding.actualKnot m`의 고전 자이페르트 종수와 고전 슬라이스 종수가 각각 1이고 아래 네 부등식이 함께 성립함을 Lean에서 확인한다.

```text
⌈(m : ℝ) / 87⌉ ≤ properPositiveClaspNumber K
              ≤ properClaspNumber K
              ≤ geometricUnknottingNumber K
              ≤ m
```

정확한 정의와 전체 타입은 [검사 진입점](clean_build/src/KnotClean.lean)을 참조한다. [최종 선언](clean_build/src/KnotHolonomy/ProofExecution20261113/ReplayedSectionComplete.lean)의 이름은 `KnotHolonomy.ProofExecution20261113.ReplayedSectionComplete.all_six`이다.

## 논문

[영문 논문 PDF](paper/paper.pdf)와 [LaTeX 원고](paper/paper.tex)를 함께 제공한다. 첫 두 쪽에서 증명 전략을 설명한다. 그림 1은 부호가 고정된 매듭을, 7쪽은 한 주파수에서 얻는 두 부등식을 보여 준다. 부록 B에서는 각 논증에 쓰인 Lean 파일을 찾을 수 있다. PDF는 형식화의 수학적 해설이다.

논문만 다시 조판하려면 `paper` 안에서 `pdflatex -no-shell-escape -halt-on-error paper.tex`를 세 번 실행한다. 이 작업은 Lean 빌드와 독립적이다.

## 빌드 방법

**Release의 이름이 `-source.zip`으로 끝나는 첨부 파일**에는 모든 Lean 파일이 이미 풀려 있다. ZIP의 압축을 해제하고 `clean_build` 디렉터리에서 아래 명령을 실행한다. 기본 빌드 대상은 `KnotClean`이다.

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 LAKE_NO_CACHE=1 lake --no-cache build
```

**Git으로 복제하거나 GitHub가 자동 생성하는 소스 아카이브를 받은 경우** 19개 대형 텍스트 파일을 먼저 복원한다. 저장소의 최상위에서 다음 명령을 실행한다. [복원 도구](restore.py)는 로컬 gzip 파일만 사용한다. 기존 소스가 다르면 덮어쓰지 않고 중단한다.

```bash
python3 -I -B restore.py
cd clean_build
MATHLIB_NO_CACHE_ON_UPDATE=1 LAKE_NO_CACHE=1 lake --no-cache build
```

검증 환경은 Linux x86-64, Lean 4.35.0-rc3, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`이다. [Lean 도구 체인](clean_build/lean-toolchain)과 [의존 버전](clean_build/lake-manifest.json)을 유지한다. 첫 빌드에는 Git, 해당 버전의 Lean과 Lake, 의존 패키지를 받기 위한 네트워크가 필요하다. 수천 개의 모듈을 빌드한다. CPU와 메모리가 제한적이면 동시 실행 수를 줄인다. Windows에서는 짧은 상위 경로를 권장한다.

## 검증 기록

[클린 빌드 기록](VERIFICATION.json)은 준비 후 기존 프로젝트와 외부 패키지의 모듈 객체가 각각 0개인 디렉터리에서 한 번 실행한 측정값이다. 총 13,720개 모듈을 빌드했고 명령 실행 시간은 **06:05:34.563425466**였다. 운영체제의 자동 갱신으로 중단된 첫 실행은 별도로 보존했다. 같은 입력을 새 디렉터리에서 다시 빌드했으며, 이전 실행의 산출물을 재사용하지 않았다. 위 시간에서 앞선 중단, 준비, 사후 검사 및 소스 다운로드는 제외했다. 다른 환경에서는 소요 시간이 달라질 수 있다.

- 전체 타입을 적용하고 원래 증명값에서 실제로 부른 부모를 검사한다. 최종 정리의 재귀 공리는 `propext`, `Classical.choice`, `Quot.sound`다.
- 빌드는 오류 없이 종료했다. 경고 30,675건 중 20,450건은 `Try this:` 제안이다. 소스는 검증한 버전 그대로 제공한다.
- 긴 두 모듈을 분할하면서 비공개 이름과 자동 생성된 보조정리의 공유 방식이 달라졌다. 첫 비교에서 발견한 113개 차이를 추적했다. 영향받은 모듈의 선언 874쌍은 이름을 대응시키고 묶인 변수의 이름을 정리한 뒤 타입과 값이 일치했다. 생성 보조정리는 95개에서 117개로 늘었고 양쪽 모두 같은 89종의 타입·증명항으로 분류됐다. 전체 결과는 소스 재빌드와 커널 검사를 거쳤다.
- §3.6에서 옛 전술 스크립트가 남아 있지 않은 부분은 검증된 타입과 증명항을 Lean 소스에 명시했다. [ProofSource.lean](clean_build/src/ProofSource.lean)의 명령이 각 선언을 커널에 제출한다. 프로젝트의 옛 바이너리나 별도 이식 도구는 필요 없다.
- 빌드 입력은 프로젝트 Lean 파일 9,247개와 설정 3개다. [SOURCES.sha256](SOURCES.sha256)의 SHA-256은 `94c6b9c0f2ab750487095e71dbc462d4de1e2b0f86268a7af79e32533b9c74ab`이다. 파일 경로는 `clean_build/`를 기준으로 썼다.
- 최상위에서 `python3 -I -B restore.py --check`를 실행하면 입력을 쓰지 않고 해시를 대조한다. 압축본만 있는 경우에도 압축을 풀어 읽는다. 해시 검사는 Lean 빌드와 별개다.
- [외부 소스·해시·변경 기록과 라이선스](THIRD_PARTY.md)를 함께 보존한다.
