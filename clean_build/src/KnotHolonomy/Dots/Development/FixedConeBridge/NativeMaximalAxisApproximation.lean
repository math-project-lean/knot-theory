import KnotHolonomy.Dots.Development.FixedConeBridge.RegularAxisGraphApproximation

/-! A literal native maximal-domain consumer of the proved local regularity,
inverse arclength graph transport, bounded longitude term and axis cutoffs.
The conclusion is an actual source graph sequence; native descent and global
assembly are subsequent steps, and maximal=minimal is not asserted here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 200000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal Matrix Matrix.Norms.Elementwise SchwartzMap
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

/-- An actual native maximal graph pair, after two genuine chart cutoffs, is
the graph limit of actual positive-width logarithmic cutoff tests in the whole
regular-source L2 norm. Regularity, density and coefficient bounds are supplied
by the previously proved native constructions, not additional assumptions. -/
theorem native_maximal_arclength_axis_graph_sequence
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
    ∃ (F : ℕ → Source → RealForm)
      (hF : ∀ j, ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (F j))
      (hFc : ∀ j, HasCompactSupport (F j)),
      (∀ j, tsupport (F j) ⊆ {x : Source | ‖x.2‖ < R}) ∧
      ∃ k : ℕ → ℕ,
        Tendsto (fun j => regularAxisGraphPoint K hR beta hbeta (F j) (hF j) (hFc j) (k j))
          atTop (𝓝 (V, Q + smoothLongitudeMultiplier K R beta hbeta V)) := by
  have hec' : HasCompactSupport (realSchwartz eta : Spatial → ℂ) := by
    change HasCompactSupport (Complex.ofReal ∘ (eta : Spatial → ℝ))
    exact hec.comp_left (g := Complex.ofReal) rfl
  have hes' : tsupport (realSchwartz eta) ⊆ tubeArclengthSpatialRegion K c R := by
    refine Subset.trans ?_ hes
    apply closure_mono
    intro x hx
    change (eta x : ℂ) ≠ 0 at hx
    change eta x ≠ 0
    intro hz
    exact hx (by rw [hz]; rfl)
  obtain ⟨v,hv,hd,_⟩ := native_maximal_arclength_local_H1 K hn ell z₀ b c hR0 hR hRS
    A hA hreg q hcompat beta hbeta hcollar u g hw chi hc hs
  have hm := arclength_H1_mem_axis_graph_closure K c hR beta hbeta
    (realSchwartz eta) hec' hes' v
  dsimp only at hm
  rw [hv,hd] at hm
  exact exists_regular_axis_graph_sequence K hR beta hbeta _ _ hm

end KnotHolonomy.Dots.Development.FixedConeBridge
