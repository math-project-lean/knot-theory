# 포함한 외부 소스와 고지

[모듈별 출처와 변경표](notices/MODULES.tsv)는 아래 여섯 디렉터리에서 채택한 455개 모듈의 원본 커밋, SHA-256, 현재 SHA-256과 수정 여부를 기록한다. 경로는 `clean_build/src/`를 기준으로 한다. 외부 소스에는 각 구성 요소의 원래 고지가 적용된다. 여기서 프로젝트 전체에 새 라이선스를 부여하지 않는다.

| 디렉터리 | 모듈 | 고정한 출처와 동봉 문서 |
|---|---:|---|
| `ClassicalSVK/` | 5 | [classical-svk-lean](https://github.com/Arthur742Ramos/classical-svk-lean/tree/874680e16db88b4a41daadf56eafbac79fd2f748) · [LICENSE](notices/ClassicalSVK/LICENSE) |
| `Lean4/` | 29 | 위 저장소가 사용한 [Directed Topology](https://github.com/Dominique-Lawson/Directed-Topology-Lean-4/tree/009529606c66d37ef93b4b81b8587f71ce4d2c56) · [LICENSE](notices/Lean4/LICENSE.md) · [원래 이식 기록](notices/Lean4/vendor-manifest.json) |
| `DifferentialGeometry/` | 99 | [differential-geometry](https://github.com/qinz1yang/differential-geometry/tree/788efe97894474c032de6dfb1289d515f613d15a) · [LICENSE](notices/DifferentialGeometry/LICENSE) · [NOTICE](notices/DifferentialGeometry/NOTICE) |
| `ClassificationOfSurfaces/` | 124 | [Classification of Compact Surfaces](https://github.com/mccorvie/ClassificationOfSurfaces/tree/e3c7230fe78d7b056a415d9ecae6f77887046b32) · [LICENSE](notices/ClassificationOfSurfaces/LICENSE) · [변경 내용](notices/ClassificationOfSurfaces/CURRENT_PIN_PORT.diff) |
| `TauCeti/` | 197 | [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/d2083f0f1dd2136d02467ba36efbbe1af612e89c) · [LICENSE](notices/TauCeti/LICENSE) · [추가 모듈 변경 내용](notices/TauCeti/PORT.diff) |
| `EllipticPdes/` | 1 | [EllipticPDE의 콤팩트 연산자](https://github.com/alejandro-soto-franco/EllipticPDE/blob/66a67fa452df1db6483d1aea5402ee11546a53d2/lean/EllipticPdes/Fredholm/CompactOperator.lean) · [LICENSE](notices/EllipticPdes/LICENSE) |

`TauCeti`에서 §3.6용으로 추가한 148개는 `d2083f0f1dd2136d02467ba36efbbe1af612e89c`을 기준으로 대조했다. 131개는 경로와 내용이 같고, 17개는 기준 소스와의 차이를 위 패치에 기록했다. `EllipticPdes` 파일은 표의 커밋과 내용이 같다.

기존 외부 모듈 306개 중 19개는 [버전 1에서 중복 import와 해당 구간의 줄바꿈을 정리](notices/IMPORTS_FROM_V1.diff)했다. `ClassificationOfSurfaces`는 기존 이식 패치에 이 차이를 이어서 적용한다.

`ClassificationOfSurfaces`는 Lean 4.32.0에서 4.35.0-rc3로 이식하는 과정에서 121개 파일이 바뀌었다. 위 패치와 import 변경 기록에 그 차이를 남겼다. `TauCeti`의 기존 49개 모듈에 해당하는 두 커밋은 `685a599a1b53d8daa96eb3f8f58558fb92eaa951`과 `150fd074bd243fffed2b6ade14201306a4a6afed`다. `Lean4`는 `ClassicalSVK`와 함께 채택한 시점의 해시와 그보다 앞선 이식 기록을 구분한다.

`DifferentialGeometry/External/CanonicalTopology`의 [LICENSE](notices/DifferentialGeometry/External/CanonicalTopology/LICENSE), [기존 변경 기록](notices/DifferentialGeometry/External/CanonicalTopology/MODIFICATIONS.md), [선행 소스 대응](notices/DifferentialGeometry/External/CanonicalTopology/SOURCE_MAP.json)을 함께 보존했다. 원래 고지와 변경 기록에는 이 부분집합에 포함되지 않은 파일의 정보도 있다.

[두 증명의 출처를 밝힌 소스](clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalASDLinearizationToNativeFredholmPRO002HigherSeries.lean)는 Sébastien Gouëzel의 [Mathlib 원본](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/MeasureTheory/Function/LpSpace/InfiniteSum.lean)에 있는 두 증명을 로컬 선언명으로 사용한다. [Mathlib 라이선스](notices/Mathlib/LICENSE)를 동봉했다.

[프로젝트 안에서 외부 논증을 일부 활용한 모듈](notices/ADAPTATIONS.tsv)은 원래 출처와 사용 범위를 각 파일의 주석에 표시했다. Tau Ceti, Mathlib과 [GinibrePoincare](https://github.com/djalilchafai/ginibre-poincare/tree/a1b2ba84e7dad8ba11b5c49a18b986a762a00a41)의 자료를 사용했다. 실수 시간에 맞춘 세 모듈에는 원래 MIT 고지와 허가문이 들어 있다.

그 밖에 빌드 시 Git에서 가져오는 외부 패키지의 저장소와 고정 커밋은 [lake-manifest.json](clean_build/lake-manifest.json)에 있다.
