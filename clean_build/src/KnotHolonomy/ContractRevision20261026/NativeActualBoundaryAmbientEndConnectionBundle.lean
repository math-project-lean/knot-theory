import KnotHolonomy.ContractRevision20261026.NativeActualBoundaryEndPrerequisitesBundle

/-!
Exact original28 actual ambient Abar body with SAME rank-one parallel reduction.

Every mathematical body below was individually whole SOURCE-passed. The old
210-owner actually timed out at120.215s; it provides NO whole or prefix credit.
The former164-owner actually SOURCE-passed at105.711s and is preserved as such.
The stricter136 ->28 ->46 division reduces measured runtime exposure while
leaving the native120s limit and all flags unchanged. No unexecuted strict
phase is called a failure. Every new owner needs its OWN whole SOURCE,
all-owned recursive axiom audit and same-source strict check.

Only imports and outer isolated section names change. Original bodies,
declaration guards, options, hB radius, signs, full B, both ends, allt>1,
all tangent vectors and every original smooth complement section remain.
Previously qualified owners stay external. Each later owner imports only
its immediate exact predecessor, which exports the earlier prerequisites.
SOURCE requires actual PASS receipts for the entire unqualified closure;
strict validation requires the predecessor's actual qualified receipt.
External restore and formal adoption remain separate gates.

No full OffAxis atlas, joint Raw/weighted analysis, cap/Euler/signature/final
intersection, full03.06 or full6-10 completion is asserted by this assembly.
-/


section NormalEndThreeOwnerExactBody13

/-!
The actual ambient end correction on the original arbitrary bundle E. Its
matrix is the original whole-sphere coefficient pulled through the original
seam, conjugated by the SAME relative-section frame, and multiplied by the
actual closed-support cutoff and the unchanged literal time cutoff. The
connection is the actual qualified parallel connection plus this one-form.
No smoothness, frame, extension or compatibility certificate is an input.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualBoundaryAmbientEndMatrix
open NativeActualEndCorrectionCutoff NativeActualFundamentalMatrixAction
open NativeActualSectionUnitaryFrame NativeActualRelativeNormalReduction
open NativeActualSectionNormalSupport
open KnotHolonomy.ContractRevision20261027
open NativeSmoothUnitarySectionConnection NativeActualUnitaryConnectionCompatibility
open NativeActualAmbientSU2Connection (physicalHermitian physicalHermitian_apply
  physicalDeterminant physicalDeterminant_apply realBilinear_weighted_sum)


namespace KnotHolonomy.ContractRevision20261026.NativeActualFrameMatrixAction

attribute [local instance] LieRing.ofAssociativeRing
universe u
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  (B : NativeSU2Bundle.{u} M) (S : NativeSmoothUnitarySectionConnection.Data B)

/-- Literal conjugation by the same actual section frame, with the existing
zero totalizations outside its actual nonzero domain. -/
def matrixConjugation (y : M) : Matrix2 →L[ℝ] B.Fiber y →L[ℝ] B.Fiber y :=
  ((ContinuousLinearMap.compL ℝ (B.Fiber y) SU2Model (B.Fiber y)).flip
    ((NativeSmoothUnitarySectionConnection.coordinateMap B S y).restrictScalars ℝ)).comp
      (((ContinuousLinearMap.compL ℝ SU2Model SU2Model (B.Fiber y))
        ((frameMap B S y).restrictScalars ℝ)).comp actualMatrixAction)

theorem matrixConjugation_apply (y : M) (a : Matrix2) (w : B.Fiber y) :
    matrixConjugation B S y a w =
      frameMap B S y (actualMatrixAction a
        (NativeSmoothUnitarySectionConnection.coordinateMap B S y w)) := rfl

theorem matrixConjugation_complex_smul (y : M) (a : Matrix2) (z : ℂ) (w : B.Fiber y) :
    matrixConjugation B S y a (z • w) = z • matrixConjugation B S y a w := by
  rw [matrixConjugation_apply, map_smul, actualMatrixAction_complex_smul,
    map_smul, matrixConjugation_apply]

theorem matrixConjugation_hermitian (y : M) (a : Matrix2) (ha : a ∈ su2)
    (v w : B.Fiber y) :
    inner ℂ (matrixConjugation B S y a v) w +
      inner ℂ v (matrixConjugation B S y a w) = 0 := by
  by_cases hy : y ∈ S.domain
  · rw [← NativeSmoothUnitarySectionConnection.coordinateMap_inner B S y hy
      (matrixConjugation B S y a v) w,
      ← NativeSmoothUnitarySectionConnection.coordinateMap_inner B S y hy
        v (matrixConjugation B S y a w)]
    simp only [matrixConjugation_apply, coordinateMap_frameMap B S y hy]
    exact actualMatrixAction_hermitian a ha _ _
  · simp only [matrixConjugation_apply, frameMap, dif_neg hy,
      ContinuousLinearMap.zero_apply, inner_zero_left, inner_zero_right, add_zero]

theorem matrixConjugation_determinant (y : M) (a : Matrix2) (ha : a ∈ su2)
    (v w : B.Fiber y) :
    B.determinant y ![matrixConjugation B S y a v, w] +
      B.determinant y ![v, matrixConjugation B S y a w] = 0 := by
  by_cases hy : y ∈ S.domain
  · rw [← NativeSmoothUnitarySectionConnection.coordinateMap_determinant B S y hy
      (matrixConjugation B S y a v) w,
      ← NativeSmoothUnitarySectionConnection.coordinateMap_determinant B S y hy
        v (matrixConjugation B S y a w)]
    simp only [matrixConjugation_apply, coordinateMap_frameMap B S y hy]
    exact actualMatrixAction_determinant a ha _ _
  · rw [← physicalDeterminant_apply B y, ← physicalDeterminant_apply B y]
    simp only [matrixConjugation_apply, frameMap, dif_neg hy,
      ContinuousLinearMap.zero_apply, map_zero, add_zero]

end KnotHolonomy.ContractRevision20261026.NativeActualFrameMatrixAction

namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryEndConnection

open NativeActualFrameMatrixAction
attribute [local instance] LieRing.ofAssociativeRing
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
local notation "IH" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, Model 4 →L[ℝ] SU2Model))
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

def actualEndLocalOneForm (omega : ℝ) (side : Bool) (q : Ambient d) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    E.AmbientFiber q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] E.AmbientFiber q := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  exact ((matrixConjugation E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q).comp
    (actualEndCorrectionTimeCutoff (actualSeamRealTime G side q) •
      actualAmbientEndMatrix G E nu ell B hB omega side q)).flip

theorem actualEndLocalOneForm_apply (omega : ℝ) (side : Bool) (q : Ambient d)
    (w : E.AmbientFiber q) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ v : TangentSpace (𝓡 4) q,
    actualEndLocalOneForm G E nu ell B hB omega side q w v =
      frameMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q
        (actualMatrixAction
          (actualEndCorrectionTimeCutoff (actualSeamRealTime G side q) •
            actualAmbientEndMatrix G E nu ell B hB omega side q v)
          (NativeSmoothUnitarySectionConnection.coordinateMap E.bundle
            (NativeActualParallelBoundaryReduction.sectionData G E) q w)) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro v
  rfl

/-- Actual local regularity on the ORIGINAL correction domain. Every input to
the composed frame and matrix is supplied by the existing actual construction. -/
theorem actualEndLocalOneForm_smooth (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (side : Bool)
    (σ : (q : Ambient d) → E.AmbientFiber q)
    (hσ : ASDReference.SmoothAmbientSection E σ) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
        (fun y : Ambient d => TangentSpace (𝓡 4) y →L[ℝ] E.AmbientFiber y)) :=
      Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
        (Model 4) (TangentSpace (𝓡 4) (M := Ambient d)) SU2Model E.AmbientFiber
    ContMDiffOn (𝓡 4) IH ∞
      (fun q => (⟨q, actualEndLocalOneForm G E nu ell B hB omega side q (σ q)⟩ :
        TotalSpace (Model 4 →L[ℝ] SU2Model)
          (fun q : Ambient d => TangentSpace (𝓡 4) q →L[ℝ] E.AmbientFiber q)))
      (actualEndCorrectionDomain G E side) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
      (fun y : Ambient d => TangentSpace (𝓡 4) y →L[ℝ] E.AmbientFiber y)) :=
    Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
      (Model 4) (TangentSpace (𝓡 4) (M := Ambient d)) SU2Model E.AmbientFiber
  let S := NativeActualParallelBoundaryReduction.sectionData G E
  let U := actualEndCorrectionDomain G E side
  have hσ' : ContMDiff (𝓡 4) IF ∞
      (fun q => (⟨q, σ q⟩ : TotalSpace SU2Model E.bundle.Fiber)) := hσ
  have hc : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (coefficientSection E.bundle S σ) U :=
    (coefficientSection_contMDiffOn E.bundle S σ hσ'.contMDiffOn).mono
      (fun q hq => hq.2)
  have hp : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun z : TangentBundle (𝓡 4) (Ambient d) => z.proj) := contMDiff_proj _
  have hM : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 4) (Ambient d) =>
        actualAmbientEndMatrix G E nu ell B hB omega side z.proj z.2)
      {z | z.proj ∈ U} :=
    (actualAmbientEndMatrix_smooth G E nu ell B hB hnu omega hcompat side).mono
      (fun z hz => hz.1)
  have ht : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q => actualEndCorrectionTimeCutoff (actualSeamRealTime G side q)) U :=
    (actualEndCorrectionTimeCutoff_smooth.contMDiff.comp_contMDiffOn
      (actualSeamRealTime_smooth G side)).mono (fun q hq => hq.1)
  have hcp := hc.comp hp.contMDiffOn (fun z hz => hz)
  have htp := ht.comp hp.contMDiffOn (fun z hz => hz)
  have ha := (actualMatrixAction.contDiff.contMDiff.comp_contMDiffOn (htp.smul hM)).clm_apply hcp
  letI : TopologicalSpace (Ambient d × SU2Model) :=
    @instTopologicalSpaceProd (Ambient d) SU2Model inferInstance inferInstance
  have hpair : ContMDiffOn (𝓡 4).tangent IF ∞
      (fun z : TangentBundle (𝓡 4) (Ambient d) =>
        (z.proj, actualMatrixAction
          (actualEndCorrectionTimeCutoff (actualSeamRealTime G side z.proj) •
            actualAmbientEndMatrix G E nu ell B hB omega side z.proj z.2)
          (coefficientSection E.bundle S σ z.proj))) {z | z.proj ∈ U} :=
    hp.contMDiffOn.prodMk ha
  have hF : ContMDiffOn IF IF ∞
      (fun z : Ambient d × SU2Model =>
        (⟨z.1, frameMap E.bundle S z.1 z.2⟩ : TotalSpace SU2Model E.AmbientFiber))
      (Prod.fst ⁻¹' (S.domain : Set (Ambient d))) :=
    frameTotal_contMDiffOn E.bundle S
  have hf := hF.comp hpair (fun z hz => hz.2)
  apply NativeSmoothConnectionGluing.homSection_contMDiffOn_of_evaluation U U.isOpen
    (fun q => actualEndLocalOneForm G E nu ell B hB omega side q (σ q))
  exact hf

theorem actualEndLocalOneForm_complex_smul (omega : ℝ) (side : Bool) (q : Ambient d)
    (z : ℂ) (w : E.AmbientFiber q) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ v : TangentSpace (𝓡 4) q,
    actualEndLocalOneForm G E nu ell B hB omega side q (z • w) v =
      z • actualEndLocalOneForm G E nu ell B hB omega side q w v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro v
  exact matrixConjugation_complex_smul E.bundle (NativeActualParallelBoundaryReduction.sectionData G E)
    q _ z w

theorem actualEndLocalOneForm_hermitian (omega : ℝ) (side : Bool) (q : Ambient d)
    (w z : E.AmbientFiber q) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ v : TangentSpace (𝓡 4) q,
    inner ℂ (actualEndLocalOneForm G E nu ell B hB omega side q w v) z +
      inner ℂ w (actualEndLocalOneForm G E nu ell B hB omega side q z v) = 0 := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro v
  exact matrixConjugation_hermitian E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q _
    (su2.smul_mem _ (actualAmbientEndMatrix_su2 G E nu ell B hB omega side q v)) w z

theorem actualEndLocalOneForm_determinant (omega : ℝ) (side : Bool) (q : Ambient d)
    (w z : E.AmbientFiber q) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ v : TangentSpace (𝓡 4) q,
    E.bundle.determinant q ![actualEndLocalOneForm G E nu ell B hB omega side q w v, z] +
      E.bundle.determinant q ![w, actualEndLocalOneForm G E nu ell B hB omega side q z v] = 0 := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro v
  exact matrixConjugation_determinant E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q _
    (su2.smul_mem _ (actualAmbientEndMatrix_su2 G E nu ell B hB omega side q v)) w z

def actualEndCorrectionOneForm (omega : ℝ) (q : Ambient d) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    E.AmbientFiber q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] E.AmbientFiber q := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  exact ∑ side : Bool, actualEndCorrectionCutoff G E side q •
    actualEndLocalOneForm G E nu ell B hB omega side q

theorem actualEndCorrectionOneForm_apply (omega : ℝ) (q : Ambient d)
    (w : E.AmbientFiber q) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ v : TangentSpace (𝓡 4) q,
    actualEndCorrectionOneForm G E nu ell B hB omega q w v =
      ∑ side : Bool, actualEndCorrectionCutoff G E side q •
        actualEndLocalOneForm G E nu ell B hB omega side q w v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro v
  simp only [actualEndCorrectionOneForm, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply]

theorem actualEndCorrectionOneForm_smooth (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ))
    (σ : (q : Ambient d) → E.AmbientFiber q)
    (hσ : ASDReference.SmoothAmbientSection E σ) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
        (fun y : Ambient d => TangentSpace (𝓡 4) y →L[ℝ] E.AmbientFiber y)) :=
      Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
        (Model 4) (TangentSpace (𝓡 4) (M := Ambient d)) SU2Model E.AmbientFiber
    ContMDiff (𝓡 4) IH ∞
      (fun q => (⟨q, actualEndCorrectionOneForm G E nu ell B hB omega q (σ q)⟩ :
        TotalSpace (Model 4 →L[ℝ] SU2Model)
          (fun q : Ambient d => TangentSpace (𝓡 4) q →L[ℝ] E.AmbientFiber q))) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
      (fun y : Ambient d => TangentSpace (𝓡 4) y →L[ℝ] E.AmbientFiber y)) :=
    Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
      (Model 4) (TangentSpace (𝓡 4) (M := Ambient d)) SU2Model E.AmbientFiber
  have hterm (side : Bool) : ContMDiff (𝓡 4) IH ∞
      (fun q => (⟨q, actualEndCorrectionCutoff G E side q •
        actualEndLocalOneForm G E nu ell B hB omega side q (σ q)⟩ :
          TotalSpace (Model 4 →L[ℝ] SU2Model)
            (fun q : Ambient d => TangentSpace (𝓡 4) q →L[ℝ] E.AmbientFiber q))) := by
    have hc := actualEndCorrectionCutoff_properties G E side
    exact hc.1.contMDiffOn.smul_section_of_tsupport
      (actualEndCorrectionDomain G E side).isOpen hc.2.2.2
      (actualEndLocalOneForm_smooth G E nu ell B hB hnu omega hcompat side σ hσ)
  have hs := ContMDiff.sum_section (s := Finset.univ) (fun side _ => hterm side)
  simpa only [actualEndCorrectionOneForm, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply] using hs

theorem actualEndCorrectionOneForm_complex_smul (omega : ℝ) (q : Ambient d)
    (z : ℂ) (w : E.AmbientFiber q) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ v : TangentSpace (𝓡 4) q,
    actualEndCorrectionOneForm G E nu ell B hB omega q (z • w) v =
      z • actualEndCorrectionOneForm G E nu ell B hB omega q w v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro v
  rw [actualEndCorrectionOneForm_apply, actualEndCorrectionOneForm_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro side hside
  rw [actualEndLocalOneForm_complex_smul]
  exact smul_comm _ _ _

theorem actualEndCorrectionOneForm_hermitian (omega : ℝ) (q : Ambient d)
    (w z : E.AmbientFiber q) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ v : TangentSpace (𝓡 4) q,
    inner ℂ (actualEndCorrectionOneForm G E nu ell B hB omega q w v) z +
      inner ℂ w (actualEndCorrectionOneForm G E nu ell B hB omega q z v) = 0 := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro v
  rw [← physicalHermitian_apply E.bundle q, ← physicalHermitian_apply E.bundle q,
    actualEndCorrectionOneForm_apply, actualEndCorrectionOneForm_apply, realBilinear_weighted_sum]
  apply Finset.sum_eq_zero
  intro side hside
  rw [physicalHermitian_apply, physicalHermitian_apply,
    actualEndLocalOneForm_hermitian, smul_zero]

theorem actualEndCorrectionOneForm_determinant (omega : ℝ) (q : Ambient d)
    (w z : E.AmbientFiber q) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ v : TangentSpace (𝓡 4) q,
    E.bundle.determinant q ![actualEndCorrectionOneForm G E nu ell B hB omega q w v, z] +
      E.bundle.determinant q ![w, actualEndCorrectionOneForm G E nu ell B hB omega q z v] = 0 := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro v
  rw [← physicalDeterminant_apply E.bundle q, ← physicalDeterminant_apply E.bundle q,
    actualEndCorrectionOneForm_apply, actualEndCorrectionOneForm_apply, realBilinear_weighted_sum]
  apply Finset.sum_eq_zero
  intro side hside
  rw [physicalDeterminant_apply, physicalDeterminant_apply,
    actualEndLocalOneForm_determinant, smul_zero]

/-- The actual same-object splice; the existing qualified parallel ambient
connection is used literally as the base of addOneForm. -/
def actualBoundaryEndConnection (omega : ℝ) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ASDReference.AmbientConnection E := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  exact (NativeActualParallelBoundaryReduction.data G E nu ell B hB).val.addOneForm
    (actualEndCorrectionOneForm G E nu ell B hB omega)

theorem actualBoundaryEndConnection_apply (omega : ℝ)
    (σ : (q : Ambient d) → E.AmbientFiber q) (q : Ambient d) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ v : TangentSpace (𝓡 4) q,
    actualBoundaryEndConnection G E nu ell B hB omega σ q v =
      (NativeActualParallelBoundaryReduction.data G E nu ell B hB).val σ q v +
        actualEndCorrectionOneForm G E nu ell B hB omega q (σ q) v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro v
  rfl

theorem actualBoundaryEndConnection_smooth (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
        (fun y : Ambient d => TangentSpace (𝓡 4) y →L[ℝ] E.AmbientFiber y)) :=
      Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
        (Model 4) (TangentSpace (𝓡 4) (M := Ambient d)) SU2Model E.AmbientFiber
    CovariantDerivative.ContMDiffCovariantDerivative
      (actualBoundaryEndConnection G E nu ell B hB omega) ∞ := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
      (fun y : Ambient d => TangentSpace (𝓡 4) y →L[ℝ] E.AmbientFiber y)) :=
    Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
      (Model 4) (TangentSpace (𝓡 4) (M := Ambient d)) SU2Model E.AmbientFiber
  refine ⟨⟨?_⟩⟩
  intro σ hσ
  have hs : ASDReference.SmoothAmbientSection E σ := by
    simpa [ASDReference.SmoothAmbientSection, contMDiffOn_univ] using hσ
  have h0 := (NativeActualParallelBoundaryReduction.data G E nu ell B hB).property.1
  have ha := h0.contMDiff.contMDiff hσ
  exact ha.add_section
    (actualEndCorrectionOneForm_smooth G E nu ell B hB hnu omega hcompat σ hs).contMDiffOn

theorem actualBoundaryEndConnection_su2 (omega : ℝ) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ASDReference.AmbientSU2Condition E
      (actualBoundaryEndConnection G E nu ell B hB omega) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  have h0 := (NativeActualParallelBoundaryReduction.data G E nu ell B hB).property.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro f σ hf hσ q v
    rw [actualBoundaryEndConnection_apply, actualBoundaryEndConnection_apply,
      h0.1 f σ hf hσ q v, actualEndCorrectionOneForm_complex_smul, smul_add]
    abel
  · intro σ τ hσ hτ q v
    rw [h0.2.1 σ τ hσ hτ q v,
      actualBoundaryEndConnection_apply, actualBoundaryEndConnection_apply,
      inner_add_left, inner_add_right]
    have hc := actualEndCorrectionOneForm_hermitian G E nu ell B hB omega q (σ q) (τ q) v
    linear_combination -hc
  · intro σ τ hσ hτ q v
    rw [h0.2.2 σ τ hσ hτ q v,
      actualBoundaryEndConnection_apply, actualBoundaryEndConnection_apply]
    simp only [← physicalDeterminant_apply E.bundle q, map_add, ContinuousLinearMap.add_apply]
    have hc := actualEndCorrectionOneForm_determinant G E nu ell B hB omega q (σ q) (τ q) v
    simp only [← physicalDeterminant_apply E.bundle q] at hc
    linear_combination -hc

theorem actualEndCorrectionCutoff_zero_off_seam (side : Bool) (q : Ambient d)
    (hq : q ∉ originalSeamOpen G side) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    actualEndCorrectionCutoff G E side q = 0 := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  by_contra hn
  have hs : q ∈ tsupport (actualEndCorrectionCutoff G E side) :=
    subset_closure (show q ∈ Function.support (actualEndCorrectionCutoff G E side) from hn)
  exact hq (((actualEndCorrectionCutoff_properties G E side).2.2.2 hs).1)

/-- Both original ends use the full actual B coefficient. Every t >= 1 is
covered, and the opposite end's correction vanishes by the ORIGINAL disjoint
whole seams, not by an assumed separation certificate. -/
theorem actualEndCorrectionOneForm_wholeEnd (omega : ℝ) (side : Bool)
    (p : UnitS3) (t : EndTime) (ht : 1 ≤ (t : ℝ))
    (w : E.AmbientFiber (originalEndWithZero d side (p, t))) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ v : TangentSpace (𝓡 4) (originalEndWithZero d side (p, t)),
    actualEndCorrectionOneForm G E nu ell B hB omega (originalEndWithZero d side (p, t)) w v =
      frameMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E)
        (originalEndWithZero d side (p, t))
        (actualMatrixAction
          (actualAmbientEndMatrix G E nu ell B hB omega side
            (originalEndWithZero d side (p, t)) v)
          (NativeSmoothUnitarySectionConnection.coordinateMap E.bundle
            (NativeActualParallelBoundaryReduction.sectionData G E)
            (originalEndWithZero d side (p, t)) w)) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro v
  let q := originalEndWithZero d side (p, t)
  have hclosed : q ∈ originalClosedEnd d side := by
    rw [originalClosedEnd_eq_range]
    exact ⟨(p, t), rfl⟩
  have hone := (actualEndCorrectionCutoff_properties G E side).2.2.1 q hclosed
  have hother (j : Bool) (hj : j ≠ side) : actualEndCorrectionCutoff G E j q = 0 := by
    apply actualEndCorrectionCutoff_zero_off_seam G E j q
    have hs := originalClosedEnd_subset_seam G side hclosed
    cases side <;> cases j
    · exact (hj rfl).elim
    · exact fun hjq => Set.disjoint_left.mp (originalSeam_ranges_disjoint d) hjq hs
    · exact fun hjq => Set.disjoint_left.mp (originalSeam_ranges_disjoint d) hs hjq
    · exact (hj rfl).elim
  rw [actualEndCorrectionOneForm_apply]
  rw [Finset.sum_eq_single side
    (fun j hjmem hj => by rw [hother j hj, zero_smul]) (by simp)]
  rw [hone, one_smul, actualEndLocalOneForm_apply, actualSeamRealTime_end,
    actualEndCorrectionTimeCutoff_one _ ht, one_smul]

theorem actualBoundaryEndConnection_wholeEnd (omega : ℝ) (side : Bool)
    (σ : (q : Ambient d) → E.AmbientFiber q)
    (p : UnitS3) (t : EndTime) (ht : 1 ≤ (t : ℝ)) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ v : TangentSpace (𝓡 4) (originalEndWithZero d side (p, t)),
    actualBoundaryEndConnection G E nu ell B hB omega σ
        (originalEndWithZero d side (p, t)) v =
      localConnection E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) σ
        (originalEndWithZero d side (p, t)) v +
      frameMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E)
        (originalEndWithZero d side (p, t))
        (actualMatrixAction
          (actualAmbientEndMatrix G E nu ell B hB omega side
            (originalEndWithZero d side (p, t)) v)
          (NativeSmoothUnitarySectionConnection.coordinateMap E.bundle
            (NativeActualParallelBoundaryReduction.sectionData G E)
            (originalEndWithZero d side (p, t)) (σ (originalEndWithZero d side (p, t))))) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro v
  have hclosed : originalEndWithZero d side (p, t) ∈ originalClosedEnd d side := by
    rw [originalClosedEnd_eq_range]
    exact ⟨(p, t), rfl⟩
  rw [actualBoundaryEndConnection_apply, actualEndCorrectionOneForm_wholeEnd G E nu ell B hB
    omega side p t ht]
  rw [(NativeActualParallelBoundaryReduction.data G E nu ell B hB).property.2.2.2
    side σ _ hclosed]

/-- The SAME original B-dependent reduction, expressed in the SAME actual
relative-section frame on its entire original N_B. -/
theorem actualBoundaryProjection_frame
    (q : actualBoundaryNormalNeighborhood G E nu ell B hB) (w : E.AmbientFiber q.val) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    (actualBoundaryNormalReduction G E nu ell B hB).projection q w =
      frameMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q.val
        (NativeActualParallelBoundaryReduction.firstProjection
          (NativeSmoothUnitarySectionConnection.coordinateMap E.bundle
            (NativeActualParallelBoundaryReduction.sectionData G E) q.val w)) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  let S := NativeActualParallelBoundaryReduction.sectionData G E
  have hqU : q.val ∈ S.domain :=
    ((actualBoundaryNormalNeighborhood_closure_properties G E nu ell B hB).1
      (subset_closure q.property)).1
  have hc (v : E.AmbientFiber q.val) :
      NativeSmoothUnitarySectionConnection.coordinateMap E.bundle S q.val v =
        actualRelativeUnitaryCoordinates G E ⟨q.val, hqU⟩ v := by
    simp only [NativeSmoothUnitarySectionConnection.coordinateMap, dif_pos hqU]
    rfl
  have hf (v : SU2Model) : frameMap E.bundle S q.val v =
      actualRelativeUnitaryFrame G E ⟨q.val, hqU⟩ v := by
    simp only [frameMap, dif_pos hqU]
    rfl
  change actualRelativeAmbientProjector G E q.val w = _
  rw [hc w, hf, NativeActualParallelBoundaryReduction.firstProjection_apply]
  have h := actualRelativeUnitaryFrame_projection G E ⟨q.val, hqU⟩
    (actualRelativeUnitaryCoordinates G E ⟨q.val, hqU⟩ w)
  simpa only [actualRelativeUnitaryFrame, LinearIsometryEquiv.symm_apply_apply] using h

/-- Actual commutation on N_B. Nonzero support puts the point in the original
seam; nonzero time cutoff puts it in the original closed end. The already
proved whole-end coefficient then supplies the required commutation. -/
theorem actualEndCorrectionOneForm_projection (omega : ℝ)
    (q : actualBoundaryNormalNeighborhood G E nu ell B hB)
    (w : E.AmbientFiber q.val) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ v : TangentSpace (𝓡 4) q.val,
    actualEndCorrectionOneForm G E nu ell B hB omega q.val
        ((actualBoundaryNormalReduction G E nu ell B hB).projection q w) v =
      (actualBoundaryNormalReduction G E nu ell B hB).projection q
        (actualEndCorrectionOneForm G E nu ell B hB omega q.val w v) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro v
  let S := NativeActualParallelBoundaryReduction.sectionData G E
  let P := ((actualBoundaryNormalReduction G E nu ell B hB).projection q).restrictScalars ℝ
  let F := (frameMap E.bundle S q.val).restrictScalars ℝ
  let C := (NativeSmoothUnitarySectionConnection.coordinateMap E.bundle S q.val).restrictScalars ℝ
  let Q := NativeActualParallelBoundaryReduction.firstProjection
  have hqU : q.val ∈ S.domain :=
    ((actualBoundaryNormalNeighborhood_closure_properties G E nu ell B hB).1
      (subset_closure q.property)).1
  have hCF (z : SU2Model) : C (F z) = z := coordinateMap_frameMap E.bundle S q.val hqU z
  have hP (z : E.AmbientFiber q.val) : P z = F (Q (C z)) :=
    actualBoundaryProjection_frame G E nu ell B hB q z
  rw [actualEndCorrectionOneForm_apply, actualEndCorrectionOneForm_apply]
  change (∑ side : Bool, actualEndCorrectionCutoff G E side q.val •
      actualEndLocalOneForm G E nu ell B hB omega side q.val (P w) v) =
    P (∑ side : Bool, actualEndCorrectionCutoff G E side q.val •
      actualEndLocalOneForm G E nu ell B hB omega side q.val w v)
  rw [map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl
  intro side hside
  by_cases hf : actualEndCorrectionCutoff G E side q.val = 0
  · simp only [hf, zero_smul]
  have hsupport : q.val ∈ tsupport (actualEndCorrectionCutoff G E side) :=
    subset_closure (show q.val ∈ Function.support (actualEndCorrectionCutoff G E side) from hf)
  have hqseam : q.val ∈ originalSeamOpen G side :=
    ((actualEndCorrectionCutoff_properties G E side).2.2.2 hsupport).1
  let M := actualMatrixAction
    (actualEndCorrectionTimeCutoff (actualSeamRealTime G side q.val) •
      actualAmbientEndMatrix G E nu ell B hB omega side q.val v)
  have hMQ (z : SU2Model) : M (Q z) = Q (M z) := by
    by_cases ht : actualSeamRealTime G side q.val ≤ 1 / 2
    · have hz := actualEndCorrectionTimeCutoff_zero _ ht
      simp only [M, hz, zero_smul, map_zero, ContinuousLinearMap.zero_apply]
    · let p := (NativeOriginalSeamMetric.originalSeamHomeomorph G side).symm q.val
      have hp0 : 0 ≤ (p.2 : ℝ) := by
        change 0 ≤ actualSeamRealTime G side q.val
        linarith
      let t : EndTime := ⟨(p.2 : ℝ), hp0⟩
      have htime : seamTimeOfEndTime d t = p.2 := Subtype.ext rfl
      have hn := originalSeamMap_nonnegative_time d side (p.1, t)
      rw [htime] at hn
      have hi := (NativeOriginalSeamMetric.originalSeamHomeomorph G side).right_inv
        (show q.val ∈ (NativeOriginalSeamMetric.originalSeamHomeomorph G side).target by
          rw [NativeOriginalSeamMetric.originalSeamHomeomorph_target]
          exact hqseam)
      change originalSeamMap d side p = q.val at hi
      have he : q.val = originalEndWithZero d side (p.1, t) := hi.symm.trans hn
      have hbase : actualMatrixAction (actualAmbientEndMatrix G E nu ell B hB omega side q.val v)
          (Q z) = Q (actualMatrixAction (actualAmbientEndMatrix G E nu ell B hB omega side q.val v) z) := by
        have hN : originalEndWithZero d side (p.1, t) ∈
            actualBoundaryNormalNeighborhood G E nu ell B hB := by
          rw [← he]
          exact q.property
        have hh := actualAmbientEndMatrix_wholeEnd_firstProjection
          G E nu ell B hB omega side p.1 t hN v z
        erw [← he] at hh
        simpa only [Q, actualMatrixAction_apply,
          NativeActualParallelBoundaryReduction.firstProjection_apply] using hh
      simpa only [M, map_smul, ContinuousLinearMap.smul_apply] using
        congrArg (fun u => actualEndCorrectionTimeCutoff (actualSeamRealTime G side q.val) • u) hbase
  apply congrArg (fun z => actualEndCorrectionCutoff G E side q.val • z)
  change F (M (C (P w))) = P (F (M (C w)))
  rw [hP w, hP (F (M (C w))), hCF, hCF]
  exact congrArg F (hMQ (C w))

theorem actualBoundaryEndConnection_parallel (omega : ℝ) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ASDReference.ParallelReduction E (actualBoundaryNormalReduction G E nu ell B hB)
      (actualBoundaryEndConnection G E nu ell B hB omega) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  have h0 := (NativeActualParallelBoundaryReduction.data G E nu ell B hB).property.2.2.1
  intro σ hσ q v
  rw [actualBoundaryEndConnection_apply, actualBoundaryEndConnection_apply, h0 σ hσ q v]
  have hp : ASDReference.projectedSection E (actualBoundaryNormalReduction G E nu ell B hB) σ q.val =
      (actualBoundaryNormalReduction G E nu ell B hB).projection q (σ q.val) := by
    simp only [ASDReference.projectedSection, dif_pos q.property]
  rw [hp, actualEndCorrectionOneForm_projection]
  exact (map_add ((actualBoundaryNormalReduction G E nu ell B hB).projection q) _ _).symm

/-- One actual ambient connection with all three ambient fields on the same
original B-dependent reduction. The remaining complement and EndReference
obligations are not included in, or claimed by, this ambient data. -/
def actualBoundaryEndConnectionData (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    {Abar : ASDReference.AmbientConnection E //
      CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ ∧
      ASDReference.AmbientSU2Condition E Abar ∧
      ASDReference.ParallelReduction E (actualBoundaryNormalReduction G E nu ell B hB) Abar} := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  exact ⟨actualBoundaryEndConnection G E nu ell B hB omega,
    actualBoundaryEndConnection_smooth G E nu ell B hB hnu omega hcompat,
    actualBoundaryEndConnection_su2 G E nu ell B hB omega,
    actualBoundaryEndConnection_parallel G E nu ell B hB omega⟩

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryEndConnection
end
end NormalEndThreeOwnerExactBody13

