import KnotHolonomy.ProofExecution20261113.OriginalTheSmoothChangeOnAnOrdinaryPatchCarriesTheSamePhysicalReadingsToTheActualLoopVelocity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalRegularSourceReadsRecoverTheActualSmoothOrdinaryFrameChange

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame OriginalTheSameTransportedGaugeOnTheCurveReadsThePhysicalReferenceAndTheActualPerturbationTogether
set_option synthInstance.maxHeartbeats 1750000
set_option maxHeartbeats 59000000
set_option maxRecDepth 58000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheSmoothChangeOnAnOrdinaryPatchCarriesTheSamePhysicalReadingsToTheActualLoopVelocity
set_option maxHeartbeats 76000000
private abbrev actualPatchOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualPatchOperatorGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalVelocityInOneOrdinaryPatchGivesTheLoopOperatorAtEveryLiftedDerivative

universe u

private theorem smooth_ordinary_coordinates
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M] (a : M) :
    let χ := extChartAt (𝓡 4) a
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ χ χ.source := by
  intro χ
  unfold χ
  rw [extChartAt_source]
  exact contMDiffOn_extChartAt (I := 𝓡 4) (x := a) (n := ∞)

private theorem pull_back_the_open_domain
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (a : M) (D O : Set E4) (H : E4 → E4)
    (hD : IsOpen D) (ha : extChartAt (𝓡 4) a a ∈ D)
    (hH : ContDiffOn ℝ ∞ H D) (hO : MapsTo H D O) :
    let χ := extChartAt (𝓡 4) a
    let Ω := χ.source ∩ χ ⁻¹' D
    let h := fun p => H (χ p)
    IsOpen Ω ∧ a ∈ Ω ∧ ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ h Ω ∧
      MapsTo h Ω O := by
  intro χ Ω h
  have hsource : IsOpen χ.source := isOpen_extChartAt_source a
  have hopen : IsOpen Ω :=
    (continuousOn_extChartAt (I := 𝓡 4) a).isOpen_inter_preimage hsource hD
  have hcenter : a ∈ Ω := ⟨mem_extChartAt_source a, ha⟩
  have hrestrict : Ω ⊆ χ.source := inter_subset_left
  have hmaps : MapsTo χ Ω D := by
    intro p hp
    exact hp.2
  have hchart : ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ χ Ω :=
    (smooth_ordinary_coordinates a).mono hrestrict
  have hsmooth : ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ H D :=
    hH.contMDiffOn
  have hlift : ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ h Ω :=
    hsmooth.comp hchart hmaps
  exact ⟨hopen, hcenter, hlift, hO.comp hmaps⟩

private theorem ordinary_velocity_of_the_curve
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (a : M) (γ : ℝ → M) (t : ℝ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ γ)
    (hs : γ t ∈ (extChartAt (𝓡 4) a).source) :
    let χ := extChartAt (𝓡 4) a
    let z := fun s => χ (γ s)
    ∃ v₀ : E4, HasDerivAt z v₀ t := by
  intro χ z
  have hsource : IsOpen χ.source := isOpen_extChartAt_source a
  have hchart : ContMDiffAt (𝓡 4) 𝓘(ℝ, E4) ∞ χ (γ t) :=
    (smooth_ordinary_coordinates a).contMDiffAt (hsource.mem_nhds hs)
  have hpath : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 4) ∞ γ t := hγ t
  have hcoords : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) ∞ z t :=
    hchart.comp t hpath
  have hsmooth : ContDiffAt ℝ ∞ z t := hcoords.contDiffAt
  have hdiff : DifferentiableAt ℝ z t :=
    hsmooth.differentiableAt (by simp)
  exact ⟨deriv z t, hdiff.hasDerivAt⟩

private theorem nearby_coordinates_recover_the_curve
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (a : M) (D : Set E4) (γ : ℝ → M) (t : ℝ)
    (hc : ContinuousAt γ t) :
    let χ := extChartAt (𝓡 4) a
    let Ω := χ.source ∩ χ ⁻¹' D
    let z := fun s => χ (γ s)
    IsOpen Ω → γ t ∈ Ω →
      (∀ᶠ s in 𝓝 t, χ.symm (z s) = γ s) ∧
      (∀ᶠ s in 𝓝 t, z s ∈ D) := by
  intro χ Ω z hopen ht
  have hnear : ∀ᶠ s in 𝓝 t, γ s ∈ Ω :=
    hc.eventually_mem (hopen.mem_nhds ht)
  constructor
  · filter_upwards [hnear] with s hs
    exact χ.left_inv hs.1
  · filter_upwards [hnear] with s hs
    exact hs.2

private theorem lifted_velocity_is_the_directional_derivative
    (D : Set E4) (H : E4 → E4) (z : ℝ → E4)
    (t : ℝ) (v₀ v : E4)
    (hD : IsOpen D) (hH : ContDiffOn ℝ ∞ H D)
    (hx : z t ∈ D) (hz : HasDerivAt z v₀ t)
    (hv : HasDerivAt (fun s => H (z s)) v t) :
    v = fderiv ℝ H (z t) v₀ := by
  have hsmooth : ContDiffAt ℝ ∞ H (z t) :=
    hH.contDiffAt (hD.mem_nhds hx)
  have hdiff : DifferentiableAt ℝ H (z t) :=
    hsmooth.differentiableAt (by simp)
  have hlinear : HasFDerivAt H (fderiv ℝ H (z t)) (z t) :=
    hdiff.hasFDerivAt
  have hchain : HasDerivAt (H ∘ z) (fderiv ℝ H (z t) v₀) t :=
    hlinear.comp_hasDerivAt t hz
  exact hv.unique hchain


theorem the_actual_inverse_patch_supplies_the_transported_equation_at_the_derivative_of_the_chosen_lift :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    ∀ (X : Atom S) (a : P) (D : Set E4) (τ : E4 → V ≃ₗᵢ[ℝ] V),
    let b := X.frameChart
    let χ := extChartAt (𝓡 4) a
    let q := fun z => χ.symm z
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let R := restrictedFrame E b
    let U := normalizedActualAdjointFrame E b
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let read := fun z (Y : ASDAdjoint.Section E) =>
      τ z (T.continuousLinearMapAt ℝ (q z) (Y (q z)))
    let frame := fun z (B : E.Fiber (q z) ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (Y : ASDAdjoint.Section E) (v : E.Fiber (q z)),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (read z Y) (B v) =
          B (ASDAdjoint.AdjointFiber.toEnd _ (Y (q z)) v)
    IsOpen D → D ⊆ χ.target → MapsTo q D T.baseSet →
    MapsTo q D (complementFrameDomain E b) →
    ContDiffOn ℝ ∞ (fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap) D →
    χ a ∈ D → ∀ (H : E4 → E4) (O : Set E4)
      (Q : ℕ → E4 → Matrix2) (A : ℕ → Fin 4 → E4 → V)
      (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
    let Ω := χ.source ∩ χ ⁻¹' D
    let h := fun p => H (χ p)
    ContDiffOn ℝ ∞ H D → MapsTo H D O →
    (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) →
    (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) →
    (∀ z ∈ D, ∃ B, frame z B ∧
      ∀ n w, op (Q n (H z)) (B w) = B (f n (q z) w)) →
    IsOpen Ω ∧ a ∈ Ω ∧ ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ h Ω ∧ MapsTo h Ω O ∧
    ∀ (γ : ℝ → P) (t : ℝ) (P₀ : ℕ → Matrix2),
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ γ → γ t ∈ Ω →
      let z := fun s => χ (γ s)
      let x := z t
      (∀ v : E4, HasDerivAt z v t →
        let u := mfderiv 𝓘(ℝ, E4) (𝓡 4) q x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
        ∃ (r₀ r₁ : V) (d : ℕ → V),
          (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
            let s := fun w => read w Y
            DifferentiableAt ℝ s x ∧ fderiv ℝ s x v + bracket r₀ (s x) =
              τ x (T.continuousLinearMapAt ℝ (q x) (S.nativeAdjoint.val Y (q x) u))) ∧
          (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
            let s := fun p => U p (Y p)
            ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ s (q x) ∧
            mvfderiv (𝓡 4) s (q x) u + bracket r₁ (s (q x)) = U (q x) (S.nativeAdjoint.val Y (q x) u)) ∧
          (∀ n, (∑ j : Fin 4, (fderiv ℝ H x v) j • matrixRead (A n j (H x))) =
            matrixRead (r₀ + τ x (d n))) ∧
          ∀ n, P₀ n = matrixRead (r₁ + U (q x) (T.symm (q x) (d n)))) →
      ∀ v : E4, HasDerivAt (fun s => h (γ s)) v t →
        ∃ (T : ℝ → Matrix2 →L[ℝ] Matrix2) (dT : Matrix2 →L[ℝ] Matrix2) (r : Matrix2),
          HasDerivAt T dT t ∧
          (∀ M, dT M = T t M * r - r * T t M) ∧
          (∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧ ∀ M, T t M = D * M * star D) ∧
          (∀ n, ∀ᶠ s in 𝓝 t, ∀ w,
            op (T s (Q n (h (γ s)))) (R (γ s) w) = R (γ s) (f n (γ s) w)) ∧
          ∀ n, T t (∑ j : Fin 4, v j • matrixRead (A n j (h (γ t)))) + r = P₀ n := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P X a D τ b χ q T R U op read frame
    hD htarget hbase hdomain hτ ha H O Q A f Ω h
    hH hO hHerm hDet hframes
  obtain ⟨hopen, hcenter, hsmooth, hmap⟩ :=
    pull_back_the_open_domain a D O H hD ha hH hO
  refine ⟨hopen, hcenter, hsmooth, hmap, ?_⟩
  have hall : ∀ w ∈ D, ∃ B, frame w B := by
    intro w hw
    obtain ⟨B, hB, _⟩ := hframes w hw
    exact ⟨B, hB⟩
  intro γ t P₀ hγ ht z x hrows v hv
  have hx : x ∈ D := ht.2
  have hsource : γ t ∈ χ.source := ht.1
  obtain ⟨v₀, hz⟩ :=
    ordinary_velocity_of_the_curve a γ t hγ hsource
  have hvelocity : v = fderiv ℝ H x v₀ :=
    lifted_velocity_is_the_directional_derivative D H z t v₀ v
      hD hH hx hz hv
  have hc : ContinuousAt γ t := (hγ t).continuousAt
  obtain ⟨hinverse, hnear⟩ :=
    nearby_coordinates_recover_the_curve a D γ t hc hopen ht
  have heq : ∀ᶠ s in 𝓝 t, q (z s) = γ s := hinverse
  let Qγ : ℕ → ℝ → Matrix2 := fun n s => Q n (h (γ s))
  have hgauge : ∀ᶠ s in 𝓝 t, ∃ B, frame (z s) B ∧
      ∀ n w, op (Qγ n s) (B w) = B (f n (q (z s)) w) := by
    filter_upwards [hnear] with s hs
    exact hframes (z s) hs
  obtain ⟨r₀, r₁, d, hchosen, hnormalized, hrow, hreference⟩ :=
    hrows v₀ hz
  let Aγ : ℕ → Matrix2 :=
    fun n => ∑ j : Fin 4, v j • matrixRead (A n j (h (γ t)))
  have hincrements : ∀ n, ∃ w : V,
      Aγ n = matrixRead (r₀ + τ x w) ∧
      P₀ n = matrixRead (r₁ + U (q x) (T.symm (q x) w)) := by
    intro n
    refine ⟨d n, ?_, hreference n⟩
    change (∑ j : Fin 4, v j • matrixRead (A n j (H x))) =
      matrixRead (r₀ + τ x (d n))
    rw [hvelocity]
    exact hrow n
  exact
    the_two_physical_section_derivatives_and_the_same_directional_value_give_the_exact_loop_transport
      S X a D τ hD htarget hbase hdomain hτ hall
      γ z t v₀ r₀ r₁ hx hz heq hchosen hnormalized
      f Qγ Aγ P₀ hHerm hDet hgauge hincrements

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalVelocityInOneOrdinaryPatchGivesTheLoopOperatorAtEveryLiftedDerivative
