import KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointFrame
import KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointConnection
import KnotHolonomy.ContractRevision20261020.NativeSharpCommutatorBound

/-! The native trace-Hilbert coefficient of the SAME original adjoint
section on the literal product end.  Its time derivative is supplied by
the original EndReferenceCondition.  The fixed readout keeps both the
diagonal and the off-diagonal coefficient of the actual endomorphism. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeProductEndHilbertConnection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
open NativeEndFrameRegularity NativeEndReferenceCalculus NativeEndAdjointConnection
open NativeProductEndAdjointFrame NativeProductEndAdjointConnection
open NativeAdjointModelIdentification NativeSharpCommutatorBound PositiveWeightSupply
open NativeCovariantCalculus

/-- The actual diagonal and root coordinates read from the two columns.
This bounded map is independent of the point, section and connection. -/
def nativeEndHilbertReadout : (SU2Model × SU2Model) →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ).symm.toContinuousLinearMap.comp
    ((Complex.imCLM.comp
      ((PiLp.proj 2 (fun _ : Fin 2 => ℂ) 0 : SU2Model →L[ℝ] ℂ).comp
        (ContinuousLinearMap.fst ℝ SU2Model SU2Model))).prod
      ((PiLp.proj 2 (fun _ : Fin 2 => ℂ) 0 : SU2Model →L[ℝ] ℂ).comp
        (ContinuousLinearMap.snd ℝ SU2Model SU2Model)))

theorem nativeEndHilbertReadout_apply (v w : SU2Model) :
    nativeEndHilbertReadout (v,w) = WithLp.toLp 2 ((v 0).im,w 0) := rfl

theorem nativeEndHilbertReadout_model (A : AdjointModel) :
    nativeEndHilbertReadout
      (AdjointFiber.toEnd SU2Model A (EuclideanSpace.basisFun (Fin 2) ℂ 0),
       AdjointFiber.toEnd SU2Model A (EuclideanSpace.basisFun (Fin 2) ℂ 1)) =
      nativeHilbertEquiv A := by
  have h := congrArg matrixCoordinates (toMatrix_nativeHilbertEquiv A)
  simp only [SU2HilbertTrace.toMatrix_apply,matrixCoordinates_coordinateMatrix] at h
  change WithLp.toLp 2 (matrixCoordinates (modelMatrix A)) = nativeHilbertEquiv A
  exact congrArg (WithLp.toLp 2) h.symm

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

theorem nativeEndAdjointValue_eq_productFrame (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (A : Fiber E (ASDGeometry.endPoint G side p hp)) (v : SU2Model) :
    nativeEndAdjointValue E side (ASDGeometry.endPoint G side p hp) A v =
      AdjointFiber.toEnd SU2Model (nativeProductEndAdjointFrame E side p hp A) v := by
  let U := nativeProductEndUnitaryFrame E side p hp
  have hv : ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp)
      (U.symm v) = v := by
    rw [← nativeProductEndRankTwoEquiv_apply E side p hp]
    exact U.apply_symm_apply v
  have h := nativeProductEndAdjointFrame_action E side p hp A (U.symm v)
  rw [hv] at h
  have h' := nativeEndAdjointValue_action E side (ASDGeometry.endPoint G side p hp)
    ⟨p,rfl⟩ A (U.symm v)
  rw [hv] at h'
  exact h'.trans h

theorem nativeEndHilbertReadout_value (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (A : Fiber E (ASDGeometry.endPoint G side p hp)) :
    nativeEndHilbertReadout
      (nativeEndAdjointValue E side (ASDGeometry.endPoint G side p hp) A
        (EuclideanSpace.basisFun (Fin 2) ℂ 0),
       nativeEndAdjointValue E side (ASDGeometry.endPoint G side p hp) A
        (EuclideanSpace.basisFun (Fin 2) ℂ 1)) =
      nativeProductEndHilbertFrame E side p hp A := by
  change nativeEndHilbertReadout _ =
    nativeHilbertEquiv (nativeProductEndAdjointFrame E side p hp A)
  rw [nativeEndAdjointValue_eq_productFrame E side p hp,
    nativeEndAdjointValue_eq_productFrame E side p hp]
  exact nativeEndHilbertReadout_model _

/-- Totalized only outside the actual end source.  On the source this is
the original unitary adjoint coefficient, with the exact Hilbert norm. -/
def nativeProductEndHilbertSection (side : Bool) (T : Section E)
    (p : UnitS3 × Completion.PositiveTime) : SU2HilbertTrace.HilbertSU2 :=
  nativeEndHilbertReadout
    (nativeProductEndAdjointColumn E side T (EuclideanSpace.basisFun (Fin 2) ℂ 0) p,
     nativeProductEndAdjointColumn E side T (EuclideanSpace.basisFun (Fin 2) ℂ 1) p)

theorem nativeProductEndHilbertSection_apply (side : Bool) (T : Section E)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    nativeProductEndHilbertSection E side T p =
      nativeProductEndHilbertFrame E side p hp (T (ASDGeometry.endPoint G side p hp)) := by
  unfold nativeProductEndHilbertSection
  rw [nativeProductEndAdjointColumn_apply E side T _ p hp,
    nativeProductEndAdjointColumn_apply E side T _ p hp]
  exact nativeEndHilbertReadout_value E side p hp _

theorem nativeProductEndHilbertSection_norm (side : Bool) (T : Section E)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    ‖nativeProductEndHilbertSection E side T p‖ = ‖T (ASDGeometry.endPoint G side p hp)‖ := by
  rw [nativeProductEndHilbertSection_apply E side T p hp]
  exact (nativeProductEndHilbertFrame E side p hp).norm_map _

variable (J : ASDAdjoint.Geometry E)

theorem nativeProductEndAdjointColumn_contMDiffAt (side : Bool)
    (T : Section E) (hT : SmoothSection E J T) (v : SU2Model)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,SU2Model) ∞
      (nativeProductEndAdjointColumn E side T v) p := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let q := ASDGeometry.endPoint G side p hp
  obtain ⟨s,hs,hsv⟩ := exists_globalEndFrameConstant E side q ⟨p,rfl⟩ v
  have hTs := originalAdjointEnd_section_smooth E J T hT s hs
  have hsprod := endSection_constant_germ E side p hp s v hsv
  have hcol := nativeProductEndAdjointColumn_eq_endSection_germ E side p hp T s v hsprod
  exact (endSection_contMDiffAt E side
    (fun x => AdjointFiber.toEnd _ (T x) (s x)) hTs p hp).congr_of_eventuallyEq hcol

theorem nativeProductEndHilbertSection_contMDiffAt (side : Bool)
    (T : Section E) (hT : SmoothSection E J T)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (nativeProductEndHilbertSection E side T) p := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact nativeEndHilbertReadout.contDiff.comp_contMDiffAt
    ((nativeProductEndAdjointColumn_contMDiffAt E J side T hT _ p hp).prodMk_space
      (nativeProductEndAdjointColumn_contMDiffAt E J side T hT _ p hp))

theorem nativeProductEndHilbertSection_mvfderiv (side : Bool)
    (T : Section E) (hT : SmoothSection E J T)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (X : TangentSpace Completion.ambientEndModel p) :
    letI := G.ambientCharts; letI := G.ambientManifold
    mvfderiv Completion.ambientEndModel (nativeProductEndHilbertSection E side T) p X =
      nativeEndHilbertReadout
        (mvfderiv Completion.ambientEndModel
          (nativeProductEndAdjointColumn E side T (EuclideanSpace.basisFun (Fin 2) ℂ 0)) p X,
         mvfderiv Completion.ambientEndModel
          (nativeProductEndAdjointColumn E side T (EuclideanSpace.basisFun (Fin 2) ℂ 1)) p X) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let f := fun r =>
    (nativeProductEndAdjointColumn E side T (EuclideanSpace.basisFun (Fin 2) ℂ 0) r,
     nativeProductEndAdjointColumn E side T (EuclideanSpace.basisFun (Fin 2) ℂ 1) r)
  have hf : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,SU2Model × SU2Model) f p :=
    ((nativeProductEndAdjointColumn_contMDiffAt E J side T hT _ p hp).prodMk_space
      (nativeProductEndAdjointColumn_contMDiffAt E J side T hT _ p hp)).mdifferentiableAt (by simp)
  have hr := congrArg (fun L => L X)
    (clm_mvfderiv_comp Completion.ambientEndModel nativeEndHilbertReadout hf)
  have h0 := congrArg (fun L => L X)
    (clm_mvfderiv_comp Completion.ambientEndModel
      (ContinuousLinearMap.fst ℝ SU2Model SU2Model) hf)
  have h1 := congrArg (fun L => L X)
    (clm_mvfderiv_comp Completion.ambientEndModel
      (ContinuousLinearMap.snd ℝ SU2Model SU2Model) hf)
  change mvfderiv Completion.ambientEndModel (nativeProductEndHilbertSection E side T) p X =
    nativeEndHilbertReadout (mvfderiv Completion.ambientEndModel f p X) at hr
  change mvfderiv Completion.ambientEndModel
    (nativeProductEndAdjointColumn E side T (EuclideanSpace.basisFun (Fin 2) ℂ 0)) p X =
      (mvfderiv Completion.ambientEndModel f p X).1 at h0
  change mvfderiv Completion.ambientEndModel
    (nativeProductEndAdjointColumn E side T (EuclideanSpace.basisFun (Fin 2) ℂ 1)) p X =
      (mvfderiv Completion.ambientEndModel f p X).2 at h1
  rw [hr,h0,h1]

variable (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (B : ASDReference.BoundaryConnections (K := K))
  (hA : ASDReference.EndReferenceCondition E B Aref)

include hA in
/-- The literal original induced derivative along outward time becomes
the derivative of the SAME trace-Hilbert coefficient.  Its vanishing
reference term follows from the original end law, not a gauge premise. -/
theorem nativeProductEndHilbertConnection_time (side : Bool)
    (T : Section E) (hT : SmoothSection E J T)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ht : 1 < p.2.val) :
    letI := G.ambientCharts; letI := G.ambientManifold
    nativeProductEndHilbertFrame E side p hp
      (Dref.val T (ASDGeometry.endPoint G side p hp)
        (ASDGeometry.endVector G side p hp (0,1))) =
      mvfderiv Completion.ambientEndModel (nativeProductEndHilbertSection E side T) p (0,1) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [nativeProductEndHilbertSection_mvfderiv E J side T hT p hp]
  rw [← nativeProductEndAdjointConnection_time E J Aref Dref B hA side T hT p hp ht,
    ← nativeProductEndAdjointConnection_time E J Aref Dref B hA side T hT p hp ht]
  exact (nativeEndHilbertReadout_value E side p hp _).symm

theorem nativeProductEndHilbertFrame_commutator (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (A C : Fiber E (ASDGeometry.endPoint G side p hp)) :
    nativeProductEndHilbertFrame E side p hp
      (NativeWeakCurvatureConstruction.actualCommutator
        (E.Fiber (ASDGeometry.endPoint G side p hp)) A C) =
      SU2HilbertTrace.adjoint
        (SU2HilbertTrace.toActual (nativeProductEndHilbertFrame E side p hp A))
        (nativeProductEndHilbertFrame E side p hp C) := by
  change nativeHilbertEquiv (nativeProductEndAdjointFrame E side p hp
    (NativeWeakCurvatureConstruction.actualCommutator _ A C)) =
    SU2HilbertTrace.adjoint
      (SU2HilbertTrace.toActual (nativeHilbertEquiv (nativeProductEndAdjointFrame E side p hp A)))
      (nativeHilbertEquiv (nativeProductEndAdjointFrame E side p hp C))
  rw [nativeProductEndAdjointFrame_commutator]
  exact nativeHilbert_commutator _ _

#print axioms nativeProductEndHilbertSection_contMDiffAt
#print axioms nativeProductEndHilbertConnection_time
#print axioms nativeProductEndHilbertFrame_commutator

end KnotHolonomy.ContractRevision20261020.NativeProductEndHilbertConnection
