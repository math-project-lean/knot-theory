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

[논문 쪽수와 Lean 파일 대응표](paper/LEAN_GUIDE.md)에서 부호, 지수 계산, 수렴과 마지막 모순에 해당하는 소스를 바로 열 수 있다.

## 빌드

이 판에는 §3.6의 원래 증명을 포함한 Lean 소스가 모두 들어 있다. Git에서 받은 작업 트리와 [배포 ZIP](https://github.com/math-project-lean/knot-theory/releases/tag/v2.0.0) 모두 같은 방법으로 빌드한다. 별도의 파일 복원 단계가 없다.

```bash
cd clean_build
MATHLIB_NO_CACHE_ON_UPDATE=1 LAKE_NO_CACHE=1 lake --no-cache build
```

기본 대상은 [KnotClean](clean_build/src/KnotClean.lean)이다. Lean 4.35.0-rc3와 [고정 의존성](clean_build/lake-manifest.json)을 쓴다. Mathlib 커밋은 `c55e6e786f49471c72fbddbec5415808896aec1e`이다. 처음에는 Lean과 Lake, Git 및 고정 패키지를 받을 수 있는 네트워크가 필요하다. 전체 빌드에는 상당한 메모리와 저장 공간이 필요하다.

입력은 Lean 파일 **22,215개**와 설정 파일 3개다. [입력 해시 목록](SOURCES.sha256)의 SHA-256은 `e8c582d0f0f0ad3541057da0304ac042fb5b5397e2ae22e020a8eba3b8b5a0e5`이다. 빌드와 별도로 아래 명령을 `clean_build`에서 실행하면 Linux에서 입력을 대조할 수 있다.

```bash
sha256sum --check --quiet ../SOURCES.sha256
```

## §3.6의 증명과 최종 정리

[원래 원판에서의 지수 계산](clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalTheClosedPhysicalGraphCarriesTheSectionIndexIndependent.lean)에서 [주 증명의 원판 조건](clean_build/src/KnotHolonomy/ProofExecution20261113/ReplayedSectionDiskGate.lean)으로 넘어간다. [여섯 결론의 조립](clean_build/src/KnotHolonomy/ProofExecution20261113/ReplayedSectionDisk.lean)과 [최종 정리](clean_build/src/KnotHolonomy/ProofExecution20261113/ReplayedSectionComplete.lean)에서 이 결과와 원래 세 입력의 증명을 직접 사용한다.

[첫 공개판](https://github.com/math-project-lean/knot-theory/releases/tag/v1.0.0)의 최종 정리와 검사 파일을 유지했다. 그 뒤 회수한 원문을 이번 Lean 버전에 맞게 수리하고 불필요한 import와 중복 논증을 줄였다. 기존 `ProofSource`와 저장한 증명항을 읽는 명령은 제거했다. 원래 소스의 일부는 선행 모듈에서 증명한 정리를 활용해 새 정리를 만드는 Lean 메타프로그래밍을 쓴다. 이 선언들도 커널 검사를 거친다.

[최종 정리에서 실제로 참조한 파일](PROOF_FILES.tsv)은 프로젝트 전체의 import 목록과 구별해 읽을 수 있다. `type_or_value`는 최종 선언에서 타입과 증명값을 재귀적으로 따라갔을 때 닿는 파일이다. `structural`은 귀납형·생성자·재귀자 의존성까지 더한 경우, `entry_check`는 검사 진입점이다. 그 밖의 `import` 파일도 표기법이나 전술, 인스턴스, 중간 검사에 필요할 수 있다.

## 검증 결과

수정한 소스로 여섯 결론을 모두 검증했다. **이번 판은 오류를 수정한 뒤 검증을 이어서 완료했다.** 수정된 최종 소스를 빈 디렉터리에서 한 번에 빌드하는 시험은 별도로 수행하지 않았다.

| 실행 | 새로 통과한 모듈 | 재사용한 모듈 | Lake 실행 시간 | 결과 |
|---|---:|---:|---:|---|
| 1 | 22,536 | 0 | 03:29:27.734753562 | 제거한 로그 함수의 호출이 남아 중단 |
| 2 | 3,959 | 22,536 | 02:58:21.086092963 | 부모 정리의 자동 번호가 달라져 중단 |
| 3 | 374 | 26,495 | 01:04:01.652667992 | 최종 검사 통과 |

세 실행에서 통과한 모듈은 중복 없이 26,869개다. 각 모듈의 소스가 최종 입력과 일치하고 부모가 먼저 통과했는지 확인했다. 위 세 실행의 누적 시간 **07:31:50.473514517**에는 실패한 모듈의 실행 시간도 들어간다. 수정과 환경 준비, 그보다 앞선 메모리 한도 오류, 컴파일 시작 전에 차단한 시도, 후속 독립 검사는 합계에서 제외했다.

- Linux x86-64, 32 vCPU 환경에서 독립 모듈 수에 따라 각 Lean 프로세스의 스레드 수를 조절했다. 614개 파일에서 비동기 처리 옵션을 켰다.
- 전체 타입, universe 매개변수와 증명값의 직접 호출을 검사했다. 완성한 환경을 신뢰 수준 0으로 다시 열어 최종 선언에서 타입과 증명값을 재귀적으로 추적했다. 이렇게 얻은 선언은 332,136개이고, 귀납형·생성자·재귀자의 구조적 의존성까지 포함하면 332,146개다.
- 재귀적으로 사용한 공리는 `propext`, `Classical.choice`, `Quot.sound` 세 개다. 최종 실행 로그에는 이전에 기록된 메시지까지 포함해 경고 59,408건, 오류 0건이 있다.
- [환경·시간·검사 기록](VERIFICATION.json) · [외부 소스와 라이선스](THIRD_PARTY.md)
