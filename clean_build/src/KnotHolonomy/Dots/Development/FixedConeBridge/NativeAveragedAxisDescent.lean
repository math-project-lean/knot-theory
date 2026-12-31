import KnotHolonomy.Dots.Development.FixedConeBridge.NativeTensorGraphDescent
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeWholeDeckAverageL2
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeDescentProjection
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeMaximalAxisApproximation
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularRowsAverage
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCollarRowsRestriction

/-!
# Actual native descent of the regular axis graph approximation

The cutoff value and output are first identified with their literal punctured
source classes.  The actual finite deck average preserves both classes and
commutes with the original covered Cartesian Hessian.  Tensor descent then
gives genuine native compact-core approximants, hence membership in the
unchanged minimal Hessian graph.  The final consumer obtains its source
approximation from the actual maximal weak graph, without assuming regularity
or approximation.  Rational compatibility is retained in every collar step.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 200000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise SchwartzMap

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development
open SingularAnalysis SingularAnalysis.FixedCone EuclideanDirac
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections
open SU2HilbertTrace SU2OneForm SpatialHessian
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The literal smooth compact source value commutes with the genuine whole
L2 deck average; the two membership proofs represent the same function. -/
theorem nativeTensorSourceValue_regular_average
    (K : Representative) {n : ℕ} (hn : n ≠ 0) (ell : ℕ)
    {R : ℝ} (hR : R ≤ innerRadius K)
    (F : nativeTubeSourceOpen K → RealForm)
    (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F) :
    nativeTensorSourceValue K hR (regularDeckAverage K hn ell F)
      (regularDeckAverage_contMDiff K hn ell F hF)
      (regularDeckAverage_hasCompactSupport K hn ell F hc) =
    nativeWholeDeckAverageL2 K hn ell hR (nativeTensorSourceValue K hR F hF hc) := by
  symm
  exact nativeWholeDeckAverageL2_symm_toLp K hn ell hR F
    (regularSourceCompactTest_memLp K hR F hF hc)

/-- The original covered Hessian output commutes with the same genuine whole
L2 average, using the supplied differential finite-sum identity. -/
theorem nativeTensorSourceOutput_regular_average
    (K : Representative) {n : ℕ} (hn : n ≠ 0) (ell : ℕ)
    {R : ℝ} (hR : R ≤ innerRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (F : nativeTubeSourceOpen K → RealForm)
    (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F) :
    nativeTensorSourceOutput K n ell hR A hA hreg (regularDeckAverage K hn ell F)
      (regularDeckAverage_contMDiff K hn ell F hF)
      (regularDeckAverage_hasCompactSupport K hn ell F hc) =
    nativeWholeDeckAverageL2 K hn ell hR
      (nativeTensorSourceOutput K n ell hR A hA hreg F hF hc) := by
  unfold nativeTensorSourceOutput
  rw [nativeWholeDeckAverageL2_symm_toLp]
  apply congrArg (regularSourceL2Equiv K hR).symm
  apply Lp.ext
  filter_upwards [
    (nativeRegularCartesianTest_output_memLp K n ell hR A hA hreg
      (regularDeckAverage K hn ell F) (regularDeckAverage_contMDiff K hn ell F hF)
      (regularDeckAverage_hasCompactSupport K hn ell F hc)).coeFn_toLp,
    (regularDeckAverage_memLp K hn ell hR
      (nativeCartesianRows K (nativeRegularMatrix K n ell A)
        (nativeRegularMatrix_su2 K n ell A hA) F)
      (nativeRegularCartesianTest_output_memLp K n ell hR A hA hreg F hF hc)).coeFn_toLp
    ] with x hx hy
  rw [hx,hy]
  exact congrFun (nativeCartesianRows_regular_average K hn ell A hA F hF) x

/-- Restricting the actual whole cutoff value to the punctured source and
then extending its L2 class across the null axis recovers that same value. -/
theorem nativeTensorSourceValue_regularCutoffTest
    (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
    (hc : HasCompactSupport F) (hs : tsupport F ⊆ {x : Source | ‖x.2‖ < R}) (k : ℕ) :
    nativeTensorSourceValue K hR (regularCutoffTest K (regularSourceCutoffWidth k) F)
      (regularCutoffTest_contMDiff K (regularSourceCutoffWidth_pos k) F hF)
      (regularCutoffTest_hasCompactSupport K (regularSourceCutoffWidth_pos k) hR F hc hs) =
      (regularAxisGraphPoint K hR beta hbeta F hF hc k).1 := by
  apply (regularSourceL2Equiv K hR).injective
  rw [nativeTensorSourceValue, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The original covered native Hessian of the actual cutoff test has the
same L2 class as the whole regular-source output.  The collar and compatibility
are used in the literal differential restriction identity. -/
theorem nativeTensorSourceOutput_regularCutoffTest
    (K : Representative) (n ell : ℕ) {R S : ℝ} (hR : R ≤ innerRadius K) (hRS : R ≤ S)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (q : ℚ) (hcompat : (n : ℝ) * (q : ℝ) = (ell : ℝ))
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (hcollar : NativeCollarNormalForm K A (q : ℝ) beta S)
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
    (hc : HasCompactSupport F) (hs : tsupport F ⊆ {x : Source | ‖x.2‖ < R}) (k : ℕ) :
    nativeTensorSourceOutput K n ell hR A hA hreg
      (regularCutoffTest K (regularSourceCutoffWidth k) F)
      (regularCutoffTest_contMDiff K (regularSourceCutoffWidth_pos k) F hF)
      (regularCutoffTest_hasCompactSupport K (regularSourceCutoffWidth_pos k) hR F hc hs) =
      (regularAxisGraphPoint K hR beta hbeta F hF hc k).2 := by
  apply (regularSourceL2Equiv K hR).injective
  rw [nativeTensorSourceOutput, LinearIsometryEquiv.apply_symm_apply]
  change
    (nativeRegularCartesianTest_output_memLp K n ell hR A hA hreg
      (regularCutoffTest K (regularSourceCutoffWidth k) F)
      (regularCutoffTest_contMDiff K (regularSourceCutoffWidth_pos k) F hF)
      (regularCutoffTest_hasCompactSupport K (regularSourceCutoffWidth_pos k) hR F hc hs)).toLp _ =
    ((regularSourceCutoffOutput_memLp K hR (regularSourceCutoffWidth_pos k) beta hbeta F hF hc).comp_measurePreserving
      (regularSourceInclusionMeasurePreserving K hR)).toLp _
  apply Lp.ext
  filter_upwards [
    (nativeRegularCartesianTest_output_memLp K n ell hR A hA hreg
      (regularCutoffTest K (regularSourceCutoffWidth k) F)
      (regularCutoffTest_contMDiff K (regularSourceCutoffWidth_pos k) F hF)
      (regularCutoffTest_hasCompactSupport K (regularSourceCutoffWidth_pos k) hR F hc hs)).coeFn_toLp,
    ((regularSourceCutoffOutput_memLp K hR (regularSourceCutoffWidth_pos k) beta hbeta F hF hc).comp_measurePreserving
      (regularSourceInclusionMeasurePreserving K hR)).coeFn_toLp,
    regularOpenSourceMeasure_ae_radius K hR] with x hx hy hr
  rw [hx,hy]
  exact nativeRegularRows_restriction K n ell A hA q hcompat beta S hcollar
    (fun y => regularSourceCutoff (regularSourceCutoffWidth k) y • F y)
    ((regularSourceCutoff_contMDiff (regularSourceCutoffWidth_pos k)).smul hF) x
    (hr.trans_le hRS)

/-- Every actual regular axis graph limit descends, after genuine finite
averaging, into the original native minimal graph.  Its native compact graph
approximants are produced by the supplied tensor construction. -/
theorem native_axis_graph_closure_mem_minimal
    (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R S : ℝ}
    (hR : R ≤ innerRadius K) (hRS : R ≤ S)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (q : ℚ) (hcompat : (n : ℝ) * (q : ℝ) = (ell : ℝ))
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (hcollar : NativeCollarNormalForm K A (q : ℝ) beta S)
    (U G : WholeRegularSourceL2 K R)
    (hm : (U,G) ∈ closure (regularAxisGraphSet K hR beta hbeta)) :
    (nativeWholeSourceDescent K hn ell z₀ b hR U,
      nativeWholeSourceDescent K hn ell z₀ b hR G) ∈
      (minimalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph := by
  obtain ⟨F,hF,hc,hs,k,ht⟩ := exists_regular_axis_graph_sequence K hR beta hbeta U G hm
  let T : ℕ → nativeTubeSourceOpen K → RealForm := fun j =>
    regularCutoffTest K (regularSourceCutoffWidth (k j)) (F j)
  have hT : ∀ j, ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (T j) := fun j =>
    regularCutoffTest_contMDiff K (regularSourceCutoffWidth_pos (k j)) (F j) (hF j)
  have hTc : ∀ j, HasCompactSupport (T j) := fun j =>
    regularCutoffTest_hasCompactSupport K (regularSourceCutoffWidth_pos (k j)) hR (F j) (hc j) (hs j)
  have hTs : ∀ j, tsupport (T j) ⊆ {x : nativeTubeSourceOpen K | ‖x.1.2‖ < R} := fun j =>
    regularCutoffTest_tsupport_radius K (regularSourceCutoffWidth (k j)) (F j) (hs j)
  let P : ℕ → nativeTubeSourceOpen K → RealForm := fun j => regularDeckAverage K hn ell (T j)
  have hP : ∀ j, NativeTensorDeckEquivariant K n ell (P j) := fun j =>
    regularDeckAverage_equivariant K hn ell (T j)
  have hPsm : ∀ j, ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (P j) := fun j =>
    regularDeckAverage_contMDiff K hn ell (T j) (hT j)
  have hPc : ∀ j, HasCompactSupport (P j) := fun j =>
    regularDeckAverage_hasCompactSupport K hn ell (T j) (hTc j)
  have hPs : ∀ j, tsupport (P j) ⊆ {x : nativeTubeSourceOpen K | ‖x.1.2‖ < R} := fun j =>
    regularDeckAverage_tsupport_radius K hn ell (T j) (hTs j)
  have hv (j : ℕ) : nativeTensorSourceValue K hR (P j) (hPsm j) (hPc j) =
      nativeWholeDeckAverageL2 K hn ell hR
        (regularAxisGraphPoint K hR beta hbeta (F j) (hF j) (hc j) (k j)).1 := by
    exact (nativeTensorSourceValue_regular_average K hn ell hR (T j) (hT j) (hTc j)).trans
      (congrArg (nativeWholeDeckAverageL2 K hn ell hR)
        (nativeTensorSourceValue_regularCutoffTest K hR beta hbeta
          (F j) (hF j) (hc j) (hs j) (k j)))
  have ho (j : ℕ) : nativeTensorSourceOutput K n ell hR A hA hreg (P j) (hPsm j) (hPc j) =
      nativeWholeDeckAverageL2 K hn ell hR
        (regularAxisGraphPoint K hR beta hbeta (F j) (hF j) (hc j) (k j)).2 := by
    exact (nativeTensorSourceOutput_regular_average K hn ell hR A hA hreg (T j) (hT j) (hTc j)).trans
      (congrArg (nativeWholeDeckAverageL2 K hn ell hR)
        (nativeTensorSourceOutput_regularCutoffTest K n ell hR hRS A hA hreg q hcompat beta hbeta hcollar
          (F j) (hF j) (hc j) (hs j) (k j)))
  have hlim := native_tensor_graph_limit_mem_minimal K hn ell z₀ b hR A hA hreg
    P hP hPsm hPc hPs (nativeWholeDeckAverageL2 K hn ell hR U) (nativeWholeDeckAverageL2 K hn ell hR G)
    (by simpa only [hv,ho] using nativeWholeDeckAverageL2_graph_tendsto K hn ell hR ht)
  simpa only [nativeWholeSourceDescent_average] using hlim

/-- An actual maximal weak pair gives an actual native minimal graph pair
after the two proved arclength cutoffs, finite averaging and continuous tensor
descent.  No local H1, density or graph-approximation hypothesis remains. -/
theorem native_maximal_arclength_cutoff_mem_minimal
    (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) (c : Circle) {R S : ℝ}
    (hR0 : 0 < R) (hR : R ≤ innerRadius K) (hRS : R ≤ S)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p w, A p w ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (q : ℚ) (hcompat : (n : ℝ) * (q : ℝ) = (ell : ℝ))
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (hcollar : NativeCollarNormalForm K A (q : ℝ) beta S)
    (u g : H K (n : ℝ))
    (hw : (u,g) ∈ (maximalHessian K
      (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph)
    (chi : 𝓢(Spatial, ℝ)) (hc : HasCompactSupport (chi : Spatial → ℝ))
    (hs : tsupport chi ⊆ tubeArclengthSpatialRegion K c R)
    (eta : 𝓢(Spatial, ℝ)) (hec : HasCompactSupport (eta : Spatial → ℝ))
    (hes : tsupport eta ⊆ tubeArclengthSpatialRegion K c R) :
    let W := wholeRegularCoverL2Map K hn ell z₀ b hR u
    let Z := wholeRegularCoverL2Map K hn ell z₀ b hR g -
      smoothLongitudeMultiplier K R beta hbeta W
    let Uc := complexifyRealL2 (regularArclengthL2 K c R W)
    let Gc := complexifyRealL2 (regularArclengthL2 K c R Z)
    let Vc := schwartzL2Product (realSchwartz chi) Uc
    let Qc := schwartzL2Product (realSchwartz chi) Gc + cutoffCommutator (realSchwartz chi) Uc
    let V := regularArclengthExtensionL2 K c R
      (spatialRealRecoveryL2 (schwartzL2Product (realSchwartz eta) Vc))
    let Q := regularArclengthExtensionL2 K c R
      (spatialRealRecoveryL2 (schwartzL2Product (realSchwartz eta) Qc +
        cutoffCommutator (realSchwartz eta) Vc))
    (nativeWholeSourceDescent K hn ell z₀ b hR V,
      nativeWholeSourceDescent K hn ell z₀ b hR (Q + smoothLongitudeMultiplier K R beta hbeta V)) ∈
      (minimalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph := by
  dsimp only
  apply native_axis_graph_closure_mem_minimal K hn ell z₀ b hR hRS A hA hreg q hcompat
    beta hbeta hcollar
  obtain ⟨F,hF,hFc,hFs,k,ht⟩ := native_maximal_arclength_axis_graph_sequence
    K hn ell z₀ b c hR0 hR hRS A hA hreg q hcompat beta hbeta hcollar u g hw chi hc hs eta hec hes
  exact mem_closure_of_tendsto ht (Eventually.of_forall
    (fun j => ⟨F j,hF j,hFc j,hFs j,k j,rfl⟩))

end KnotHolonomy.Dots.Development.FixedConeBridge
