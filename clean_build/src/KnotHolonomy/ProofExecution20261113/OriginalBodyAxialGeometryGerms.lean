import Lean
import Lean.Util.CollectAxioms
import KnotHolonomy.ProofExecution20261113.OriginalEndProductChristoffelTransfersItsActualAmbientConnectionRows
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent
import KnotHolonomy.ProofExecution20261113.OriginalASDHasItsActualSignedPhysicalEndCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime
import KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open Set Filter Function Bundle MeasureTheory Manifold Matrix
open scoped _root_.Topology ENNReal BigOperators Matrix Matrix.Norms.Elementwise ContDiff Manifold InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis DiagonalCutoff
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
open private sum_model_basis from
  KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows

/-- The exact coordinate map selected by B2355 has a genuine local inverse.
We use the invertibility of its very same Jacobian of actual ambient tangent
columns, not an independently chosen smooth chart. -/
private theorem local_inverse_for_b2355_coordinate_itself
    (f : Model 4 → Model 4) (x : Model 4)
    (hf : ContDiffAt ℝ ∞ f x)
    (hdet : IsUnit (Matrix.of (fun r j : Fin 4 =>
      fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ j) r)).det) :
    ∃ inv : Model 4 → Model 4,
      ContDiffAt ℝ ∞ inv (f x) ∧
      inv ∘ f =ᶠ[𝓝 x] id ∧ f ∘ inv =ᶠ[𝓝 (f x)] id := by
  let L := fderiv ℝ f x
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun r j => L (b j) r)
  have hJ : IsUnit J := (Matrix.isUnit_iff_isUnit_det J).mpr hdet
  have hRead (v : Fin 4 → ℝ) (r : Fin 4) :
      (J *ᵥ v) r = L (WithLp.toLp 2 v) r := by
    rw [← sum_model_basis (WithLp.toLp 2 v), map_sum]
    change (∑ i : Fin 4, L (b i) r * v i) =
      (∑ i : Fin 4, L ((WithLp.toLp 2 v) i • b i)).ofLp r
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hInj : Function.Injective L := by
    intro v w he
    have hM : J *ᵥ (WithLp.ofLp v) = J *ᵥ (WithLp.ofLp w) := by
      ext i
      rw [hRead, hRead]
      exact congrArg (fun z : Model 4 => z i) he
    exact congrArg (WithLp.toLp 2) ((Matrix.mulVec_injective_iff_isUnit.mpr hJ) hM)
  let F : Model 4 ≃L[ℝ] Model 4 :=
    (LinearMap.linearEquivOfInjective L.toLinearMap hInj rfl).toContinuousLinearEquiv
  have hd : HasFDerivAt f (F : Model 4 →L[ℝ] Model 4) x :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph f hd (by simp)
  have hx : x ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hfx : f x ∈ e.target := e.map_source hx
  refine ⟨e.symm,hf.to_localInverse hd (by simp),?_,?_⟩
  · filter_upwards [e.open_source.mem_nhds hx] with z hz
    exact e.left_inv hz
  · filter_upwards [e.open_target.mem_nhds hfx] with z hz
    exact e.right_inv hz

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

/-- A pushed coordinate column is differentiated through the actual local
inverse. The term on the right is exactly the Hessian term in B2355, not
a vanishing ambient partial. -/
private theorem pushed_coordinate_column_derivative_in_actual_germ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (inv : F → E) (x u v : E)
    (hf : ContDiffAt ℝ ∞ f x) (hi : DifferentiableAt ℝ inv (f x))
    (hInv : inv ∘ f =ᶠ[𝓝 x] id) :
    fderiv ℝ (fun z => fderiv ℝ f (inv z) v) (f x) (fderiv ℝ f x u) =
      fderiv ℝ (fun z => fderiv ℝ f z v) x u := by
  let grad (z : E) := fderiv ℝ f z v
  have h0 : inv (f x) = x := hInv.self_of_nhds
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hg : DifferentiableAt ℝ grad x := by
    let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
    exact ev.differentiableAt.comp x hD
  have hp : DifferentiableAt ℝ (grad ∘ inv) (f x) :=
    (h0.symm ▸ hg).comp (f x) hi
  have hNear : ((grad ∘ inv) ∘ f) =ᶠ[𝓝 x] grad := by
    filter_upwards [hInv] with z hz
    exact congrArg grad hz
  have hComp := hp.hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt
  have hG := hComp.congr_of_eventuallyEq hNear.symm
  exact DFunLike.congr_fun hG.fderiv.symm u


/-- The B2355 cancellation on the original ambient coordinate coefficients is
exactly the vanishing of the original native LC slot of the pushed fields.
The near-column equality is a local-chart germ, not any change to the metric. -/
private theorem pushed_columns_have_zero_native_LC_at_axial_product_germ
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (X Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G))
      (coord inv : Model 4 → Model 4) (x u v : Model 4),
      let z := extChartAt (𝓡 4) q q
      coord x = z → ContDiffAt ℝ ∞ coord x → DifferentiableAt ℝ inv (coord x) →
      inv ∘ coord =ᶠ[𝓝 x] id →
      CovariantSobolev.chartVector q X z = fderiv ℝ coord x u →
      CovariantSobolev.chartVector q Y =ᶠ[𝓝 z] (fun w => fderiv ℝ coord (inv w) v) →
      (∀ r : Fin 4,
        (fderiv ℝ (fun w => fderiv ℝ coord w v) x u) r +
          ∑ i : Fin 4, ∑ j : Fin 4,
            CovariantSobolev.christoffel g q z r i j *
              (fderiv ℝ coord x u) i * (fderiv ℝ coord x v) j = 0) →
      CovariantSobolev.leviCivitaFormula g Y X q = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro X Y coord inv x u v z hz hf hi hInv hX hY hΓ
  have h0 : inv (coord x) = x := hInv.self_of_nhds
  have hYval : CovariantSobolev.chartVector q Y z = fderiv ℝ coord x v := by
    calc
      _ = fderiv ℝ coord (inv z) v := hY.self_of_nhds
      _ = _ := congrArg (fun w => fderiv ℝ coord w v) (hz ▸ h0)
  have hYdir :
      fderiv ℝ (CovariantSobolev.chartVector q Y) z (fderiv ℝ coord x u) =
        fderiv ℝ (fun w => fderiv ℝ coord w v) x u := by
    rw [hY.fderiv_eq, ← hz]
    exact pushed_coordinate_column_derivative_in_actual_germ coord inv x u v hf hi hInv
  unfold CovariantSobolev.leviCivitaFormula
  change (∑ r : Fin 4,
    ((fderiv ℝ (CovariantSobolev.chartVector q Y) z
      (CovariantSobolev.chartVector q X z)) r +
        ∑ i : Fin 4, ∑ j : Fin 4, CovariantSobolev.christoffel g q z r i j *
          (CovariantSobolev.chartVector q X z) i * (CovariantSobolev.chartVector q Y z) j) •
      chartFrame q z r) = 0
  simp only [hX,hYval,hYdir,hΓ,zero_smul,Finset.sum_const_zero]

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

section PulledBackActualNativeFields
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model d) M]
  [IsManifold (𝓡 d) ∞ M]

private def nativeFieldOfChartValues (a : M) (w : Model d → Model d) :
    CovariantSobolev.VectorField (n := d) (M := M) :=
  _root_.VectorField.mpullback (𝓡 d) 𝓘(ℝ, Model d) (extChartAt (𝓡 d) a)
    (fun y => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (w y))

private theorem nativeFieldOfChartValues_smoothAt (a : M) (w : Model d → Model d)
    {x : M} (hx : x ∈ (extChartAt (𝓡 d) a).source)
    (hw : ContDiffAt ℝ ∞ w (extChartAt (𝓡 d) a x)) :
    ContMDiffAt (𝓡 d) (𝓡 d).tangent ∞
      (fun y => (⟨y,nativeFieldOfChartValues a w y⟩ : TangentBundle (𝓡 d) M)) x := by
  have hW : ContMDiffAt 𝓘(ℝ, Model d) 𝓘(ℝ, Model d).tangent ∞
      (fun y : Model d => (⟨y,(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (w y)⟩ :
        TangentBundle 𝓘(ℝ, Model d) (Model d))) (extChartAt (𝓡 d) a x) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr hw
  exact hW.mpullback_vectorField_preimage
    (contMDiffAt_extChartAt' (n := ∞) (by simpa only [extChartAt_source] using hx))
    (isInvertible_mfderiv_extChartAt hx) (by simp)

private theorem chartVector_nativeFieldOfChartValues (a : M) (w : Model d → Model d)
    {z : Model d} (hz : z ∈ (extChartAt (𝓡 d) a).target) :
    CovariantSobolev.chartVector a (nativeFieldOfChartValues a w) z = w z := by
  let e := extChartAt (𝓡 d) a
  let x := e.symm z
  have hx : x ∈ e.source := e.map_target hz
  have hz' : e x = z := e.right_inv hz
  let L := mfderiv (𝓡 d) 𝓘(ℝ, Model d) e x
  have hL : ContinuousLinearMap.IsInvertible L := isInvertible_mfderiv_extChartAt hx
  let c := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e x)).symm (w (e x))
  have hComp : L (L.inverse c) = c := by
    have h := hL.inverse_apply_eq.mp (rfl : L.inverse c = L.inverse c)
    first | exact h | exact h.symm
  trans w (e x)
  · exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e x)) hComp
  · exact congrArg w hz'

end PulledBackActualNativeFields

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

universe u

open KnotHolonomy.ProofExecution20261113.OriginalEndProductChristoffelTransfersItsActualAmbientConnectionRows

/-- The native coordinate witness selected in the original product-LC
theorem has zero covariant axial connection rows, including the t,t row.
The second derivative and original Christoffel terms separately persist. -/
theorem same_original_native_axial_product_coordinates_have_zero_connection_rows
    {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega) (hGeom : S.GeometryConditions) (hn : (n : ℝ) ≠ 0) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let End := UnitS3 × Completion.PositiveTime
    let spatial : Model 4 → Model 3 := fun z => WithLp.toLp 2 (fun i : Fin 3 => z i.succ)
    ∀ (p : End) (_ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) true p ∉ range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint G true p hp
      let b := ASDGeometry.endBoundaryPoint G true p hp
      let s := extChartAt (𝓡 3) b
      let e := extChartAt (𝓡 4) q
      let x : Model 4 := WithLp.toLp 2 (Fin.cons p.2.val (s b))
      let g := S.metricData.metric
      let a4 := EuclideanSpace.basisFun (Fin 4) ℝ
      let parameter : Model 4 → End := fun z =>
        ((s.symm (spatial z)).val, if h : 0 < z 0 then ⟨z 0,h⟩ else p.2)
      ∃ (F : End → P) (inv : Model 4 → Model 4),
        F p = q ∧
        (∀ᶠ z in 𝓝 p, ∃ hz : ASDGeometry.openEndMap (d := disk) true z ∉ range (Completion.surfaceMap disk),
          F z = ASDGeometry.endPoint G true z hz) ∧
        let coord := e ∘ F ∘ parameter
        coord x = e q ∧ ContDiffAt ℝ ∞ coord x ∧ ContDiffAt ℝ ∞ inv (coord x) ∧
        inv ∘ coord =ᶠ[𝓝 x] id ∧ coord ∘ inv =ᶠ[𝓝 (coord x)] id ∧
        ∀ r j : Fin 4, (fderiv ℝ (fun w => fderiv ℝ coord w (a4 j)) x (a4 0)) r +
          ∑ i : Fin 4, ∑ k : Fin 4,
            CovariantSobolev.christoffel g q (coord x) r i k *
              (fderiv ℝ coord x (a4 0)) i * (fderiv ℝ coord x (a4 j)) k = 0 := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  dsimp only
  intro p ht hp
  let q := ASDGeometry.endPoint G true p hp
  let b := ASDGeometry.endBoundaryPoint G true p hp
  let s := extChartAt (𝓡 3) b
  let e := extChartAt (𝓡 4) q
  let x : Model 4 := WithLp.toLp 2 (Fin.cons p.2.val (s b))
  let a4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let parameter : Model 4 → UnitS3 × Completion.PositiveTime := fun z =>
    ((s.symm (WithLp.toLp 2 (fun i : Fin 3 => z i.succ))).val,
      if h : 0 < z 0 then ⟨z 0,h⟩ else p.2)
  obtain ⟨F,hFp,hnear,hq,hSmooth,hdet,_hgram,_hDiff,_hOut,hTime,_hRight,_hSpace,hTransfer⟩ :=
    the_original_end_product_christoffel_transfers_its_actual_ambient_connection_rows
      S hGeom hn true p ht hp
  let coord : Model 4 → Model 4 := e ∘ F ∘ parameter
  dsimp only at hq hSmooth hdet hTime hTransfer
  have hSmooth' : ContDiffAt ℝ ∞ coord x := hSmooth
  obtain ⟨inv, hi, hleft, hright⟩ := local_inverse_for_b2355_coordinate_itself coord x hSmooth' hdet
  refine ⟨F,inv,hFp,hnear,hq,hSmooth,hi,hleft,hright,?_⟩
  intro r j
  have hs := hTransfer r 0 j
  simp only [hTime,mul_zero,Finset.sum_const_zero] at hs
  let L (w : Model 4) : Model 4 := fderiv ℝ coord w (a4 j)
  let ev := ContinuousLinearMap.apply ℝ (Model 4) (a4 j)
  have hD := (hSmooth'.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hd : DifferentiableAt ℝ L x := ev.differentiableAt.comp x hD
  let φ : Model 4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) r
  have hφ : fderiv ℝ (fun w => L w r) x (a4 0) = (fderiv ℝ L x (a4 0)) r :=
    DFunLike.congr_fun (φ.hasFDerivAt.comp x hd.hasFDerivAt).fderiv (a4 0)
  change (fderiv ℝ L x (a4 0)) r + _ = 0
  rw [← hφ]
  exact hs.symm

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

universe u

/-- The exact original next covariant row is the derivative of the value on
the old slots when each physical slot is native-parallel along the actual
axial field. No tensorial correction is ignored. -/
private theorem actual_native_next_jet_eq_evaluation_derivative_of_parallel_slots
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (k : ℕ) (q : ASDGeometry.Complement G)
      (X : Fin (CovariantSobolev.tensorRank p (k+1)) →
        CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      (∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun x => (⟨x,X i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q) →
      (∀ i : Fin (CovariantSobolev.tensorRank p k),
        CovariantSobolev.leviCivitaFormula g (X i.succ) (X (show Fin (CovariantSobolev.tensorRank p (k+1)) from (0 : Fin (CovariantSobolev.tensorRank p k + 1)))) q = 0) →
      let Tk := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k
      D.val (fun x => Tk x (fun i => X i.succ x)) q (X (show Fin (CovariantSobolev.tensorRank p (k+1)) from (0 : Fin (CovariantSobolev.tensorRank p k + 1))) q) =
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T (k+1) q (fun i => X i q) := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT k q X hx hparallel Tk
  have hd := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT k
  have hfirst := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D.val Tk hd q X hx
  have hs := congrArg
    (fun Z : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E)
        (CovariantSobolev.tensorRank p (k+1)) => Z q (fun i => X i q))
    (AdjointHigherCovariantJets.smoothJetTensor_succ E J g A D T hT k)
  have ht := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D T hT (k+1) q)
    (fun i => X i q)
  have hzero (i : Fin (CovariantSobolev.tensorRank p k)) :
      Tk q (fun j => Function.update (fun m => X m.succ) i
        (CovariantSobolev.leviCivitaFormula g (X i.succ) (X (show Fin (CovariantSobolev.tensorRank p (k+1)) from (0 : Fin (CovariantSobolev.tensorRank p k + 1))))) j q) = 0 := by
    apply (Tk q).map_coord_zero i
    exact (congrFun (Function.update_self i
      (CovariantSobolev.leviCivitaFormula g (X i.succ) (X (show Fin (CovariantSobolev.tensorRank p (k+1)) from (0 : Fin (CovariantSobolev.tensorRank p k + 1))))) (fun m => X m.succ)) q).trans
      (hparallel i)
  have hn := hfirst
  simp only [CovariantSobolev.covariantStep, hzero, Finset.sum_const_zero, sub_zero] at hn
  exact hn.trans (hs.symm.trans ht)

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent
open private endMatrix endMatrix_realEndInclusion matrixAction matrixAction_basis hilbert_matrix_injective
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection

/-- The original framed fiber action determines the Hilbert color, with no
change of normalization of the boundary connection. -/
private theorem original_color_eq_of_all_original_fiber_actions
    (A : ASDAdjoint.AdjointModel) (B : su2)
    (h : ∀ x : SU2Model,
      ASDAdjoint.AdjointFiber.realEndInclusion SU2Model A x = matrixAction (B : Matrix2) x) :
    AdjointModelIdentification.modelIdentification.val A = SU2HilbertTrace.toActual.symm B := by
  apply hilbert_matrix_injective
  rw [← endMatrix_realEndInclusion, SU2HilbertTrace.toMatrix_symm]
  ext i j
  change ASDAdjoint.AdjointFiber.realEndInclusion SU2Model A
    (EuclideanSpace.basisFun (Fin 2) ℂ j) i = (B : Matrix2) i j
  exact (congrArg (fun z : SU2Model => z i) (h (EuclideanSpace.basisFun (Fin 2) ℂ j))).trans
    (matrixAction_basis (B : Matrix2) j i)

/-- At the actual outward axial tangent (0,1), the reference boundary
commutator in the original framed Hilbert adjoint connection is exactly
zero. This is the genuine Dref from the original raw setup. -/
private theorem actual_adjoint_colored_axial_is_ordinary
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let I := AdjointModelIdentification.modelIdentification.val
    ∀ (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
      let f := fun p : UnitS3 × Completion.PositiveTime =>
        I (originalModelAdjointCoefficientRetraction
          ((originalActualAdjointEndSection E true T p).restrictScalars ℝ))
      ∀ (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
        (hp : ASDGeometry.openEndMap (d := disk) true p ∉ Set.range (Completion.surfaceMap disk)),
        let z := ASDGeometry.endPoint G true p hp
        let w : TangentSpace Completion.ambientEndModel p := (0,1)
        let Dz := S.nativeAdjoint.val T z (ASDGeometry.endVector G true p hp w)
        f p = I (originalActualAdjointEndCoefficient E true z (T z)) ∧
          I (originalActualAdjointEndCoefficient E true z Dz) =
            mvfderiv Completion.ambientEndModel f p w := by
  dsimp only
  intro T hT p ht hp
  have h :=
    the_native_adjoint_reference_derivative_is_the_literal_boundary_hilbert_connection_on_the_same_end
      S hGeom true T hT p ht hp (0,1)
  dsimp only at h
  refine ⟨h.1,?_⟩
  have hz : ASDGeometry.endSpatialVector S.completion true p hp
      ((0,1) : TangentSpace Completion.ambientEndModel p) = 0 :=
    same_original_end_spatial_tangent_is_the_actual_product_projection S.completion true p hp (0,1)
  rw [hz, map_zero] at h
  refine h.2.trans ?_
  have hZ (x : SU2HilbertTrace.HilbertSU2) : SU2HilbertTrace.adjoint (0 : su2) x = 0 := by
    apply hilbert_matrix_injective
    simp only [SU2HilbertTrace.toMatrix_adjoint, Submodule.coe_zero, zero_mul,
      mul_zero, sub_self, map_zero]
  rw [hZ,add_zero]

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

universe u v

open KnotHolonomy.ProofExecution20261113.OriginalASDHasItsActualSignedPhysicalEndCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime

/-- The authentic original noncompact outgoing cylinder transfers a physical
core coefficient's finite norm to literal real time, without a cutoff or a
new density. The off-surface proof is the same one used by body readout. -/
theorem actual_outgoing_body_product_memLp
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    {N : Type v} [NormedAddCommGroup N] (p : ℝ≥0∞) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    let Y := ASDGeometry.endKnot (K := K) true
    let B := Complement Y
    let μ := patchedConeMeasure Y (ν : ℝ)
    ∀ (off : ∀ (y : B) (t : Completion.PositiveTime),
          ASDGeometry.openEndMap (d := disk) true (y.val,t) ∉ range (Completion.surfaceMap disk)),
      ∀ f : P → N,
        MemLp f p S.measure →
        MemLp (fun z : ℝ × B => if ht : 1 < z.1 then
          let t : Completion.PositiveTime := ⟨z.1,zero_lt_one.trans ht⟩
          f (ASDGeometry.endPoint G true (z.2.val,t) (off z.2 t))
          else 0) p (((volume : Measure ℝ).restrict (Ioi 1)).prod μ) := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  dsimp only
  intro off f hF
  obtain ⟨_,R,r,_,_,_,hOpen,_hDisjoint,hMem,hTime,_⟩ :=
    the_original_asd_has_its_actual_signed_physical_end_coordinates S
  obtain ⟨c,hPoint,_,_,hRows,_,_⟩ :=
    the_same_original_end_product_measure_reads_its_actual_restricted_real_time.{u,v}
      S hS R r hOpen hMem hTime
  let B := Complement (ASDGeometry.endKnot (K := K) true)
  let row (z : ℝ × B) : N := if ht : (1 : ℝ) < z.1 then
    f (ASDGeometry.endPoint G true (z.2.val,⟨z.1,zero_lt_one.trans ht⟩)
      (off z.2 ⟨z.1,zero_lt_one.trans ht⟩)) else 0
  have hTransfer := (hRows true (Ioi (1 : ℝ)) isOpen_Ioi.measurableSet Subset.rfl).2.2.2.2.2 N p f row
    (by
      intro z _
      change row (z.2.val,z.1) = f ((c true z).val)
      dsimp only [row]
      rw [dite_eq_left (show (1 : ℝ) < z.2.val from z.2.property)]
      exact congrArg f (Subtype.ext ((hPoint true z).symm)))
  exact hTransfer.1.mp (hF.mono_measure Measure.restrict_le_self)

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

open private endParameter liftTime liftTime_derivative liftTime_smooth spatialRead timeRead
  spatialRead_axis_zero timeRead_axis_zero parameter_derivative parameter_smooth
  from KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows

/-- The coordinate straight line used by the actual B2355 center is the
same geometric cylindrical ray at fixed original spatial point. This is an
identity of the original real time, not just an identification of tangent
slots. -/
private theorem actual_native_b2355_line_is_the_same_time_ray
    {K : Representative} (b : Complement K) (base : Completion.PositiveTime) :
    let s := extChartAt (𝓡 3) b
    let x : Model 4 := WithLp.toLp 2 (Fin.cons base.val (s b))
    let u := EuclideanSpace.basisFun (Fin 4) ℝ (0 : Fin 4)
    ∀ h : ℝ, endParameter b base (x + h • u) = (b.val,liftTime base (base.val + h)) := by
  intro s x u h
  have hSpatial : spatialRead (x + h • u) = s b := by
    rw [map_add,map_smul,show spatialRead u = 0 from spatialRead_axis_zero,smul_zero,add_zero]
    ext i
    rfl
  have hTime : timeRead (x + h • u) = base.val + h := by
    rw [map_add,map_smul,show timeRead u = 1 from timeRead_axis_zero,smul_eq_mul,mul_one]
    rfl
  change ((s.symm (spatialRead (x + h • u))).val,liftTime base (timeRead (x + h • u))) = _
  rw [hSpatial,s.left_inv (mem_extChartAt_source b),hTime]

/-- The same straight line differentiates sharply at the physical time
coordinate, with no sign or modulus normalization. -/
private theorem actual_native_b2355_axis_derivative
    {K : Representative} (b : Complement K) (base : Completion.PositiveTime) (x : Model 4)
    (hxB : spatialRead x ∈ (extChartAt (𝓡 3) b).target) (hxT : 0 < timeRead x) :
    mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel (endParameter b base) x
      (EuclideanSpace.basisFun (Fin 4) ℝ (0 : Fin 4)) = (0,1) := by
  rw [parameter_derivative b base hxB hxT]
  change (_,_) = (0,1)
  rw [spatialRead_axis_zero,timeRead_axis_zero,map_zero]

/-- In the actual original positive-time chart, the manifold's real directional
derivative in (0,1) is the strong ordinary derivative of the same fixed-y
curve in any real normed output. -/
private theorem original_actual_end_colored_ray_has_ordinary_derivative
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (y : UnitS3) (base : Completion.PositiveTime)
    (f : UnitS3 × Completion.PositiveTime → H)
    (hf : ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,H) ∞ f (y,base)) :
    HasDerivAt (fun r => f (y,liftTime base r))
      (mvfderiv Completion.ambientEndModel f (y,base) (0,1)) base.val := by
  let ray (r : ℝ) := (y,liftTime base r)
  have hbase : ray base.val = (y,base) := by
    change (y,(if ht : 0 < base.val then ⟨base.val,ht⟩ else base)) = (y,base)
    rw [dite_eq_left (show (0 : ℝ) < base.val from base.property)]
  have hy : ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ (fun _ : ℝ => y) base.val := contMDiffAt_const
  have ht := liftTime_smooth base base.property
  have hRay : ContMDiffAt 𝓘(ℝ) Completion.ambientEndModel ∞ ray base.val := hy.prodMk ht
  have hVel : mfderiv 𝓘(ℝ) Completion.ambientEndModel ray base.val 1 = (0,1) := by
    have hprod := DFunLike.congr_fun
      (mfderiv_prodMk (hy.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))) (1 : ℝ)
    change mfderiv 𝓘(ℝ) Completion.ambientEndModel ray base.val 1 = _ at hprod
    rw [mfderiv_const, liftTime_derivative base base.property] at hprod
    exact hprod
  have hFD := hf.mdifferentiableAt (by simp)
  have hFD' : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,H) f (ray base.val) := hbase.symm ▸ hFD
  have hR := hRay.mdifferentiableAt (by simp)
  have hD : DifferentiableAt ℝ (f ∘ ray) base.val := (hFD'.comp _ hR).differentiableAt
  have hCLM := mfderiv_comp_apply base.val hFD' hR (1 : ℝ)
  rw [hVel,hbase,mfderiv_eq_fderiv] at hCLM
  have h : HasDerivAt (f ∘ ray) (fderiv ℝ (f ∘ ray) base.val (1 : ℝ)) base.val :=
    hD.hasFDerivAt.hasDerivAt
  change fderiv ℝ (f ∘ ray) base.val (1 : ℝ) = _ at hCLM
  rw [hCLM] at h
  exact h

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

open private sum_model_basis from
  KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows

/-- Once the original B2355 axial Christoffel formula is available for the four
coordinate columns, the same cancellation holds for the actual spatial cone
column expressed with its fixed angular coefficients, even if that column is
not one of the coordinate basis vectors. -/
private theorem original_axial_cancellation_for_fixed_native_column
    (coord : Model 4 → Model 4) (x u : Model 4) (hC : ContDiffAt ℝ ∞ coord x)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hb : ∀ out j : Fin 4,
      (fderiv ℝ (fun w => fderiv ℝ coord w (EuclideanSpace.basisFun (Fin 4) ℝ j)) x u) out +
        ∑ i : Fin 4, ∑ k : Fin 4,
          Γ out i k * (fderiv ℝ coord x u) i *
            (fderiv ℝ coord x (EuclideanSpace.basisFun (Fin 4) ℝ j)) k = 0) :
    ∀ v : Model 4, ∀ out : Fin 4,
      (fderiv ℝ (fun w => fderiv ℝ coord w v) x u) out +
        ∑ i : Fin 4, ∑ k : Fin 4,
          Γ out i k * (fderiv ℝ coord x u) i * (fderiv ℝ coord x v) k = 0 := by
  intro v out
  let L := fderiv ℝ coord x
  let H := fderiv ℝ (fderiv ℝ coord) x u
  have hD : DifferentiableAt ℝ (fderiv ℝ coord) x :=
    (hC.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hEval (z : Model 4) :
      fderiv ℝ (fun w => fderiv ℝ coord w z) x u = H z := by
    let ev : (Model 4 →L[ℝ] Model 4) →L[ℝ] Model 4 := ContinuousLinearMap.apply ℝ (Model 4) z
    exact DFunLike.congr_fun (ev.hasFDerivAt.comp x hD.hasFDerivAt).fderiv u
  let projR (i : Fin 4) : Model 4 →L[ℝ] ℝ :=
    PiLp.proj 2 (fun _ : Fin 4 => ℝ) (𝕜 := ℝ) i
  let A : Model 4 →L[ℝ] ℝ := (projR out).comp H +
    ∑ i : Fin 4, ∑ k : Fin 4, (Γ out i k * (L u) i) • ((projR k).comp L)
  have hA (z : Model 4) : A z = (H z) out +
      ∑ i : Fin 4, ∑ k : Fin 4, Γ out i k * (L u) i * (L z) k := by
    simp only [A, _root_.add_apply, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, projR, PiLp.proj_apply]
  have hZero (j : Fin 4) : A (EuclideanSpace.basisFun (Fin 4) ℝ j) = 0 := by
    rw [hA, ← hEval]
    exact hb out j
  have hFinal : A v = 0 := by
    rw [← sum_model_basis v, map_sum]
    simp only [map_smul, hZero, smul_zero, Finset.sum_const_zero]
  rwa [hA, ← hEval] at hFinal

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

open Lean in
run_cmd do
  let env ← getEnv
  let std := #[``Classical.choice,``propext,``Quot.sound]
  let heads := #[``KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace.same_original_native_axial_product_coordinates_have_zero_connection_rows,
    ``KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace.actual_outgoing_body_product_memLp]
  for n in heads do
    let some h := env.find? n | throwError m!"B2775 native geometry leaf missing {n}"
    let some body := h.value? (allowOpaque := true) | throwError "B2775 native geometry proof body missing"
    let axioms ← collectAxioms n
    if h.type.hasSorry || body.hasSorry || body.hasMVar || !axioms.all std.contains then
      logInfo m!"B2775_AXIAL_GEOMETRY_LEAF_NOT_CLEAN {n}"
    else
      logInfo m!"B2775_AXIAL_GEOMETRY_LEAF_STD3 {n}"

namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
open Lean in
run_cmd do
  let env ← getEnv
  let std := #[``Classical.choice,``propext,``Quot.sound]
  let leaves := #[``local_inverse_for_b2355_coordinate_itself,
    ``pushed_coordinate_column_derivative_in_actual_germ,
    ``pushed_columns_have_zero_native_LC_at_axial_product_germ,
    ``nativeFieldOfChartValues_smoothAt,
    ``chartVector_nativeFieldOfChartValues,
    ``actual_native_next_jet_eq_evaluation_derivative_of_parallel_slots,
    ``original_color_eq_of_all_original_fiber_actions,
    ``actual_adjoint_colored_axial_is_ordinary,
    ``actual_native_b2355_line_is_the_same_time_ray,
    ``actual_native_b2355_axis_derivative,
    ``original_actual_end_colored_ray_has_ordinary_derivative,
    ``original_axial_cancellation_for_fixed_native_column]
  for n in leaves do
    let some h := env.find? n | throwError m!"unresolved original geometry leaf {n}"
    let some body := h.value? (allowOpaque := true) | throwError m!"value missing for {n}"
    let axioms ← collectAxioms n
    if h.type.hasSorry || body.hasSorry || body.hasMVar || !axioms.all std.contains then
      logInfo m!"B2775_EXACT_NARROW_PRIVATE_GEOMETRY_NOT_CLEAN {n}"
    else
      logInfo m!"B2775_EXACT_NARROW_PRIVATE_GEOMETRY_STD3 {n}"
end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
