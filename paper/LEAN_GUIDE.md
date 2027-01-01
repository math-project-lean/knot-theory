# 논문에서 Lean 증명까지

[논문 PDF](paper.pdf)와 [TeX 원고](paper.tex)의 쪽수에 맞춰 주요 파일을 골랐다. 아래의 ‘§3.6’은 형식화에서 원판의 지수를 공급하는 단계에 붙여 둔 번호다. 논문의 절 번호와는 별개다.

최종 명제를 먼저 읽으려면 [KnotClean.lean](../clean_build/src/KnotClean.lean)의 `example`과 그 아래의 직접 호출 검사를 본다. 가정은 자연수 `m`에 대해 `2 ≤ m`이다. 대상은 `OrientedDoubleTwistEmbedding.actualKnot m`으로 고정된다. 양의 이중점을 세는 부등식에서는 대표의 부호가 중요하다.

| PDF 쪽 | 논증 | Lean 파일 |
|---|---|---|
| 1–4 | 대표와 부호를 고정하고 최소치를 실현하는 원판 하나로 줄인다. | [여섯 결론의 전체 타입](../clean_build/src/KnotClean.lean) · [최소 원판으로의 환원](../clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalFullConclusionIsExactlyOneMinimizingSourceDiskBound.lean) |
| 5–7 | 선택한 주파수에서의 위상 추정과 두 전하의 간격을 비교한다. | [주파수의 1/6 상계](../clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalActualSpectralActionIsBelowOneSixthOfItsFrequency.lean) · [두 절단의 공통 오차 한계](../clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalOneQuantitativeMarginKillsBothActualCutCharges.lean) |
| 8–11 | 같은 중심선을 따라 두 물리적 적분을 계산하고 이탈 분기를 특정한다. | [두 적분](../clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalTheSameCoreLineComputesBothPhysicalFluxes.lean) · [이탈 분기로의 환원](../clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalAllSixConclusionsReduceToOneZeroUniverseChargedEscape.lean) |
| 12–14, 23–25 | 실수 절단면, 기준 접속의 지수, 두 끝과 열 계산을 연결한다. | [원판의 지수 조건](../clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalTheClosedPhysicalGraphCarriesTheSectionIndexIndependent.lean) · [주 증명으로의 대입](../clean_build/src/KnotHolonomy/ProofExecution20261113/ReplayedSectionDiskGate.lean) |
| 14–17 | 집중과 이탈을 배제하고 같은 닫힌 자취 안에서 극한을 얻는다. | [선택한 해의 수렴](../clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalEveryChosenZeroTraceSequenceHasALimitInTheSameClosedSaturatedTrace.lean) |
| 18–19 | 끝에서의 절단과 가약 해가 속하는 궤도를 확인한다. | [끝에서의 절단](../clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalTheTraceKernelReadsAUnitOpenEndCut.lean) · [가약 궤도의 유일성](../clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalEveryReducibleHighZeroReturnsToTheSameActualOrbit.lean) |
| 19–22 | 고차 공간에서 해를 보정하고 보호된 반직선과 경계 조건을 연결한다. | [보정 평면](../clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalTheSamePerturbedPlaneLiesInTheZeroTimeSlice.lean) · [경계의 모순](../clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalOneProtectedRayContradictsTheSameAffineSurgery.lean) |
| 22–23, 25–26 | 원판 조건을 대입하고 원래 세 입력으로 최종 정리를 닫는다. | [두 끝의 축 게이지](../clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalTheActualAxisGaugeCompletesBothEndsIndependent.lean) · [원판 논증](../clean_build/src/KnotHolonomy/ProofExecution20261113/ReplayedSectionDisk.lean) · [최종 정리](../clean_build/src/KnotHolonomy/ProofExecution20261113/ReplayedSectionComplete.lean) |

## §3.6을 따라가는 순서

각 단계에서 어떤 자료를 정리의 입력으로 고정하는지 보려면 파일 끝의 결론과 바로 위의 증명을 함께 읽는다.

1. 가중치를 바꿔도 두 캡의 계산에 공통으로 쓰는 자료 — [공통 자료](../clean_build/src/FixedData036.lean) · [같은 증인으로의 이동](../clean_build/src/StableWitness036.lean)
2. 두 방향의 물리적 시험식과 역방향 추정 — [두 방향의 판독](../clean_build/src/RetainedCross.lean) · [양 끝의 시험식](../clean_build/src/PhysicalTests.lean) · [역방향 추정](../clean_build/src/PhysicalReverse.lean)
3. 원통과 두 캡을 붙인 뒤 얻는 지수 등식 — [지수 관계](../clean_build/src/PlainNeck.lean) · [실제 자료로 특수화](../clean_build/src/ActualPlain.lean) · [열핵 극한과의 동치](../clean_build/src/GaussianNeck.lean)
4. 원판 위의 국소수와 축 계산 — [법선 영점 수](../clean_build/src/NormalNumber036.lean) · [축의 등식](../clean_build/src/AxisBalance036.lean) · [같은 기준 접속의 열 계산](../clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalTheReferenceAxisReadsTheActualTraceAtEveryDegree.lean)
5. 기준 접속 하나로 두 조건을 공급하는 단계 — [두 조건의 동시 공급](../clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalOneReferenceHasNoPositiveTestAndTheSmallWeightedIndex.lean) · [원래 원판의 지수 조건](../clean_build/src/KnotHolonomy/ProofExecution20261113/OriginalTheClosedPhysicalGraphCarriesTheSectionIndexIndependent.lean)

최종 정리 `all_six`는 원판 논증에 `((actualGaussFour_goal, actualSeifertPairing), actualOriginalExceptionalPairingOutput)`을 대입한다. 원판의 지수 계산을 주 증명에 대입할 때는 우주 준위 0의 `same_disk_gate`를 쓴다. 바깥의 `all_six`는 원래 우주 매개변수 `u`를 유지한다.

[파일별 실제 참조표](../PROOF_FILES.tsv)는 최종 결과에서 재귀적으로 도달한 선언 수를 담고 있다. [검증 기록](../VERIFICATION.json)에서 전체 공리와 측정 범위를 확인할 수 있다. 이 안내는 논문의 논증과 소스의 대응을 설명하며 문장별 동치에 대한 별도의 형식화까지 주장하지 않는다.
