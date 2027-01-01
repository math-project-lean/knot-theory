import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02
import GP041071ActualPositiveRayConsumerV2
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001

namespace P019AdoptedExact
theorem piece_chart_eq (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Completion.Geometry d.disk) (p : Geometry.GP02.Piece x d G) :
    Geometry.GP02.actualPieceChart x d G p =
      GP031066SharedAtlas.actualPieceChart x d G p := by
  rcases p with (p | p) | p <;> rfl

theorem atlas_raw_eq (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Completion.Geometry d.disk) :
    Geometry.GP02.actualPieceChartedSpace x d G =
      GP031066SharedAtlas.actualPieceChartedSpace x d G := by
  apply ChartedSpace.ext
  · have h : Geometry.GP02.actualPieceChart x d G = GP031066SharedAtlas.actualPieceChart x d G :=
      funext (piece_chart_eq x d G)
    exact congrArg Set.range h
  · funext q
    exact piece_chart_eq x d G (collarRepresentative (actualTwoCapOverlap x d G) q)

theorem atlas_eq (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw d.disk n x.omega) :
    (actualGP02 x d n S).ordinaryCharts =
      GP031066SharedAtlas.actualPieceChartedSpace x d S.completion :=
  (actualGP02 x d n S).ordinaryCharts_eq.trans (atlas_raw_eq x d S.completion)

theorem ray_iff (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw d.disk n x.omega)
    (q : ActualTwoCapAttachment x d S.completion) (w : Fin 4 → KnotHolonomy.Dots.SharedGeometry.E4) :
    (actualGP02 x d n S).positive q w ↔ GP041071.positiveQuotientFrame x d S.completion q w := by
  let p := collarRepresentative (actualTwoCapOverlap x d S.completion) q
  have hp : collarQuotient (actualTwoCapOverlap x d S.completion) p = q := by
    exact collarRepresentative_spec _ _
  rw [← hp, (actualGP02 x d n S).positive_piece p, GP041071.positiveQuotientFrame_piece x d S.completion (GP031044Record.actual_same_completion x d n S) p w]
  rcases p with (p | p) | p <;>
    simp only [Geometry.GP02.piecePositive, GP041071.piecePositive,
      Geometry.GP02.transportedPositive, GP041071.transportedPositive] <;>
    erw [atlas_raw_eq x d S.completion] <;> rfl
end P019AdoptedExact
#print axioms P019AdoptedExact.piece_chart_eq
#print axioms P019AdoptedExact.atlas_eq
#print axioms P019AdoptedExact.ray_iff
