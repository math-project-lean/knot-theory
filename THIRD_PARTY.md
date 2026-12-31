# 포함한 외부 소스와 고지

[모듈별 출처와 변경표](notices/MODULES.tsv)는 아래 다섯 디렉터리에서 채택한 306개 모듈의 원본 커밋, SHA-256, 현재 SHA-256과 수정 여부를 기록한다. 경로는 `clean_build/src/`를 기준으로 한다. 외부 소스에는 각 구성 요소의 원래 고지가 적용된다. 여기서 프로젝트 전체에 새 라이선스를 부여하지 않는다.

| 디렉터리 | 모듈 | 고정한 출처와 동봉 문서 |
|---|---:|---|
| `ClassicalSVK/` | 5 | [classical-svk-lean](https://github.com/Arthur742Ramos/classical-svk-lean/tree/874680e16db88b4a41daadf56eafbac79fd2f748) · [LICENSE](notices/ClassicalSVK/LICENSE) |
| `Lean4/` | 29 | 위 저장소가 사용한 [Directed Topology](https://github.com/Dominique-Lawson/Directed-Topology-Lean-4/tree/009529606c66d37ef93b4b81b8587f71ce4d2c56) · [LICENSE](notices/Lean4/LICENSE.md) · [원래 이식 기록](notices/Lean4/vendor-manifest.json) |
| `DifferentialGeometry/` | 99 | [differential-geometry](https://github.com/qinz1yang/differential-geometry/tree/788efe97894474c032de6dfb1289d515f613d15a) · [LICENSE](notices/DifferentialGeometry/LICENSE) · [NOTICE](notices/DifferentialGeometry/NOTICE) |
| `ClassificationOfSurfaces/` | 124 | [Classification of Compact Surfaces](https://github.com/mccorvie/ClassificationOfSurfaces/tree/e3c7230fe78d7b056a415d9ecae6f77887046b32) · [LICENSE](notices/ClassificationOfSurfaces/LICENSE) · [변경 내용](notices/ClassificationOfSurfaces/CURRENT_PIN_PORT.diff) |
| `TauCeti/` | 49 | Tau Ceti의 기하 모듈 18개와 흐름·Sard·Morse 관련 모듈 31개 · [LICENSE](notices/TauCeti/LICENSE) |

`ClassificationOfSurfaces`는 Lean 4.32.0에서 4.35.0-rc3로 이식하는 과정에서 121개 파일이 바뀌었다. 각 경로의 차이는 위 변경표와 패치에서 확인할 수 있다. `TauCeti`의 두 커밋은 `685a599a1b53d8daa96eb3f8f58558fb92eaa951`과 `150fd074bd243fffed2b6ade14201306a4a6afed`다. `Lean4`는 `ClassicalSVK`와 함께 채택한 시점의 해시와 그보다 앞선 이식 기록을 구분한다.

`DifferentialGeometry/External/CanonicalTopology`의 [LICENSE](notices/DifferentialGeometry/External/CanonicalTopology/LICENSE), [기존 변경 기록](notices/DifferentialGeometry/External/CanonicalTopology/MODIFICATIONS.md), [선행 소스 대응](notices/DifferentialGeometry/External/CanonicalTopology/SOURCE_MAP.json)을 함께 보존했다. 원래 고지와 변경 기록에는 이 부분집합에 포함되지 않은 파일의 정보도 있다.

[두 증명의 출처를 밝힌 소스](clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalASDLinearizationToNativeFredholmPRO002HigherSeries.lean)는 Sébastien Gouëzel의 [Mathlib 원본](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/MeasureTheory/Function/LpSpace/InfiniteSum.lean)에 있는 두 증명을 로컬 선언명으로 사용한다. [Mathlib 라이선스](notices/Mathlib/LICENSE)를 동봉했다.

그 밖에 빌드 시 Git에서 가져오는 외부 패키지의 저장소와 고정 커밋은 [lake-manifest.json](clean_build/lake-manifest.json)에 있다.
