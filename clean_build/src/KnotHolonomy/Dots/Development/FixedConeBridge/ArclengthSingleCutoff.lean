import KnotHolonomy.Dots.Development.FixedConeBridge.NativeSourceLocalizedGraph
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! The second arclength localization needs only one prescribed cutoff.
A genuine compact smooth plateau supplies the auxiliary inner cutoff; exact
product and derivative identities then remove it from both graph components. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise SchwartzMap LineDeriv

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.EuclideanDirac
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Every compact subset of a Spatial open set has a compact smooth plateau
whose entire topological support remains in that open set. -/
theorem exists_spatial_compact_plateau (Ω : Set Spatial) (hΩ : IsOpen Ω)
    (s : Set Spatial) (hs : IsCompact s) (hsΩ : s ⊆ Ω) :
    ∃ chi : 𝓢(Spatial,ℝ), HasCompactSupport (chi : Spatial → ℝ) ∧
      tsupport chi ⊆ Ω ∧
      (∀ x ∈ s, (chi : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1)) ∧
      (∀ x, 0 ≤ chi x ∧ chi x ≤ 1) := by
  obtain ⟨L,hL,hsL,hLΩ⟩ := exists_compact_between hs hΩ hsΩ
  obtain ⟨f,hf1,hf0,hfb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,Spatial) hs.isClosed hsL (n := (⊤ : ℕ∞))
  have hsupp : support (f : Spatial → ℝ) ⊆ L := by
    intro x hx
    by_contra hn
    exact hx (hf0 x hn)
  have hfc : HasCompactSupport (f : Spatial → ℝ) :=
    HasCompactSupport.of_support_subset_isCompact hL hsupp
  refine ⟨hfc.toSchwartzMap f.contMDiff.contDiff,hfc,?_,?_,hfb⟩
  · exact (closure_minimal hsupp hL.isClosed).trans hLΩ
  · intro x hx
    exact hf1.filter_mono (nhds_le_nhdsSet hx)

theorem spatialRealScalarProduct_absorb (chi eta : 𝓢(Spatial,ℝ))
    (h1 : ∀ x ∈ tsupport eta, chi x = 1) (U : RealSpatialL2) :
    spatialRealScalarProduct eta (spatialRealScalarProduct chi U) =
      spatialRealScalarProduct eta U := by
  apply Lp.ext
  filter_upwards [spatialRealScalarProduct_ae eta (spatialRealScalarProduct chi U),
    spatialRealScalarProduct_ae chi U,spatialRealScalarProduct_ae eta U] with x hl hc hr
  rw [hl,hc,hr]
  by_cases hx : x ∈ tsupport eta
  · rw [h1 x hx,one_smul]
  · have hz : eta x = 0 := notMem_support.mp (fun hh => hx (subset_tsupport _ hh))
    rw [hz,zero_smul,zero_smul]

theorem spatialRealScalarProduct_const_operator (phi : 𝓢(Spatial,ℝ))
    (B : RealForm →L[ℝ] RealForm) (U : RealSpatialL2) :
    spatialRealScalarProduct phi (B.compLpL 2 (volume : Measure Spatial) U) =
      B.compLpL 2 (volume : Measure Spatial) (spatialRealScalarProduct phi U) := by
  apply Lp.ext
  filter_upwards [spatialRealScalarProduct_ae phi (B.compLpL 2 (volume : Measure Spatial) U),
    B.coeFn_compLpL U,B.coeFn_compLpL (spatialRealScalarProduct phi U),
    spatialRealScalarProduct_ae phi U] with x hl hb hr hu
  rw [hl,hb,hr,hu,map_smul]

theorem spatialRealCutoffCommutator_absorb (chi eta : 𝓢(Spatial,ℝ))
    (h1 : ∀ x ∈ tsupport eta, chi x = 1) (U : RealSpatialL2) :
    spatialRealCutoffCommutator eta (spatialRealScalarProduct chi U) =
      spatialRealCutoffCommutator eta U := by
  simp only [spatialRealCutoffCommutator,sum_apply,ContinuousLinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [spatialRealScalarProduct_absorb chi (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} eta)
    (fun x hx => h1 x (SchwartzMap.tsupport_lineDerivOp_subset _ eta hx))]

theorem spatialRealScalarProduct_derivative_zero (chi eta : 𝓢(Spatial,ℝ))
    (h1 : ∀ x ∈ tsupport eta, (chi : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1))
    (i : Fin 3) (U : RealSpatialL2) :
    spatialRealScalarProduct eta
      (spatialRealScalarProduct (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} chi) U) = 0 := by
  apply Lp.ext
  filter_upwards [spatialRealScalarProduct_ae eta
      (spatialRealScalarProduct (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} chi) U),
    spatialRealScalarProduct_ae (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} chi) U,
    Lp.coeFn_zero (RealForm) 2 (volume : Measure Spatial)] with x hl hc hz
  rw [hl,hc,hz]
  change _ = (0 : RealForm)
  by_cases hx : x ∈ tsupport eta
  · have hd : (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} chi : 𝓢(Spatial,ℝ)) x = 0 := by
      simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv,(h1 x hx).fderiv_eq,
        fderiv_const_apply,zero_apply]
    rw [hd,zero_smul,smul_zero]
  · have he : eta x = 0 := notMem_support.mp (fun hh => hx (subset_tsupport _ hh))
    rw [he,zero_smul]

/-- The derivative of the auxiliary plateau contributes exactly zero after
multiplication by the prescribed cutoff. -/
theorem spatialRealScalarProduct_cutoffCommutator_zero (chi eta : 𝓢(Spatial,ℝ))
    (h1 : ∀ x ∈ tsupport eta, (chi : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1))
    (U : RealSpatialL2) :
    spatialRealScalarProduct eta (spatialRealCutoffCommutator chi U) = 0 := by
  simp only [spatialRealCutoffCommutator,sum_apply,ContinuousLinearMap.comp_apply,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [spatialRealScalarProduct_const_operator,spatialRealScalarProduct_derivative_zero chi eta h1,
    map_zero]

theorem arclengthSourceScalarMultiplier_absorb (K : Representative) (c : Circle) (R : ℝ)
    (chi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (chi : Spatial → ℝ))
    (ht : tsupport chi ⊆ (tubeArclengthSpatialChart K c).target)
    (eta : 𝓢(Spatial,ℝ)) (hec : HasCompactSupport (eta : Spatial → ℝ))
    (het : tsupport eta ⊆ (tubeArclengthSpatialChart K c).target)
    (h1 : ∀ x ∈ tsupport eta, chi x = 1) (U : WholeRegularSourceL2 K R) :
    arclengthSourceScalarMultiplier K c R eta hec het
      (arclengthSourceScalarMultiplier K c R chi hc ht U) =
      arclengthSourceScalarMultiplier K c R eta hec het U := by
  rw [← regularArclengthExtensionL2_scalar K c R eta hec het,
    regularArclengthL2_scalar,spatialRealScalarProduct_absorb chi eta h1,
    regularArclengthExtensionL2_scalar]

theorem arclengthSourceCutoffCommutator_absorb (K : Representative) (c : Circle) (R : ℝ)
    (chi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (chi : Spatial → ℝ))
    (ht : tsupport chi ⊆ (tubeArclengthSpatialChart K c).target)
    (eta : 𝓢(Spatial,ℝ)) (hec : HasCompactSupport (eta : Spatial → ℝ))
    (het : tsupport eta ⊆ (tubeArclengthSpatialChart K c).target)
    (h1 : ∀ x ∈ tsupport eta, chi x = 1) (U : WholeRegularSourceL2 K R) :
    arclengthSourceCutoffCommutator K c R eta hec het
      (arclengthSourceScalarMultiplier K c R chi hc ht U) =
      arclengthSourceCutoffCommutator K c R eta hec het U := by
  rw [← regularArclengthExtensionL2_cutoffCommutator K c R eta hec het,
    regularArclengthL2_scalar,spatialRealCutoffCommutator_absorb chi eta h1,
    regularArclengthExtensionL2_cutoffCommutator]

theorem arclengthSourceScalarMultiplier_cutoffCommutator_zero
    (K : Representative) (c : Circle) (R : ℝ)
    (chi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (chi : Spatial → ℝ))
    (ht : tsupport chi ⊆ (tubeArclengthSpatialChart K c).target)
    (eta : 𝓢(Spatial,ℝ)) (hec : HasCompactSupport (eta : Spatial → ℝ))
    (het : tsupport eta ⊆ (tubeArclengthSpatialChart K c).target)
    (h1 : ∀ x ∈ tsupport eta, (chi : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1))
    (U : WholeRegularSourceL2 K R) :
    arclengthSourceScalarMultiplier K c R eta hec het
      (arclengthSourceCutoffCommutator K c R chi hc ht U) = 0 := by
  rw [← regularArclengthExtensionL2_scalar K c R eta hec het,
    regularArclengthL2_cutoffCommutator,spatialRealScalarProduct_cutoffCommutator_zero chi eta h1,map_zero]

/-- A single prescribed compact arclength cutoff localizes an actual maximal
pair into the unchanged native minimal graph, with its genuine derivative
commutator and with no auxiliary cutoff or local analytic hypothesis left. -/
theorem native_maximal_source_cutoff_mem_minimal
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
    (eta : 𝓢(Spatial,ℝ)) (hec : HasCompactSupport (eta : Spatial → ℝ))
    (hes : tsupport eta ⊆ tubeArclengthSpatialRegion K c R) :
    let Se := arclengthSourceScalarMultiplier K c R eta hec
      (hes.trans (arclengthRegion_target_subset K c R))
    let Ce := arclengthSourceCutoffCommutator K c R eta hec
      (hes.trans (arclengthRegion_target_subset K c R))
    let W := wholeRegularCoverL2Map K hn ell z₀ b hR u
    let G := wholeRegularCoverL2Map K hn ell z₀ b hR g
    (nativeWholeSourceDescent K hn ell z₀ b hR (Se W),
      nativeWholeSourceDescent K hn ell z₀ b hR (Se G + Ce W)) ∈
      (minimalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph := by
  dsimp only
  obtain ⟨chi,hc,hs,h1,_⟩ := exists_spatial_compact_plateau (tubeArclengthSpatialRegion K c R)
    (tubeArclengthSpatialRegion_isOpen K c R) (tsupport eta) hec hes
  have ht := hs.trans (arclengthRegion_target_subset K c R)
  have het := hes.trans (arclengthRegion_target_subset K c R)
  have hv : ∀ x ∈ tsupport eta, chi x = 1 := fun x hx => (h1 x hx).self_of_nhds
  have hm := native_maximal_source_double_cutoff_mem_minimal K hn ell z₀ b c
    hR0 hR hRS A hA hreg q hcompat beta hbeta hcollar u g hw chi hc hs eta hec hes
  dsimp only at hm
  rw [arclengthSourceScalarMultiplier_absorb K c R chi hc ht eta hec het hv,
    arclengthSourceScalarMultiplier_absorb K c R chi hc ht eta hec het hv,
    arclengthSourceScalarMultiplier_cutoffCommutator_zero K c R chi hc ht eta hec het h1,
    arclengthSourceCutoffCommutator_absorb K c R chi hc ht eta hec het hv,add_zero] at hm
  exact hm

end KnotHolonomy.Dots.Development.FixedConeBridge
