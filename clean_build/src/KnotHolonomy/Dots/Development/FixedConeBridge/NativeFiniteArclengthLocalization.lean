import KnotHolonomy.Dots.Development.FixedConeBridge.FiniteLongitudePartition
import KnotHolonomy.Dots.Development.FixedConeBridge.ArclengthScalarInverse

/-! Genuine finite assembly of all longitude cutoffs. The resulting source
operators are literal multiplication by the prescribed radial scalar and its
actual Clifford derivative. Both graph components descend into the unchanged
native minimal graph for the rational-compatible regular cover. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise SchwartzMap LineDeriv

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.EuclideanDirac
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Each actual source partition product supplies its own compact Schwartz
cutoff through the genuine chart target and zero extension. -/
def nativeLongitudeSchwartzCutoff (K : Representative) (sigma : E2 → ℝ)
    (hsigma : ContDiff ℝ ∞ sigma) (hc : HasCompactSupport sigma) (c : Circle) : 𝓢(Spatial,ℝ) :=
  arclengthSourceToSchwartz K c (nativeLongitudeRadialScalar sigma c)
    (nativeLongitudeRadialScalar_contMDiff sigma hsigma c)
    (nativeLongitudeRadialScalar_hasCompactSupport sigma hc c)
    (nativeLongitudeRadialScalar_tsupport_source K sigma c)

theorem nativeLongitudeSchwartzCutoff_hasCompactSupport (K : Representative) (sigma : E2 → ℝ)
    (hsigma : ContDiff ℝ ∞ sigma) (hc : HasCompactSupport sigma) (c : Circle) :
    HasCompactSupport (nativeLongitudeSchwartzCutoff K sigma hsigma hc c : Spatial → ℝ) :=
  arclengthSourceToSchwartz_hasCompactSupport K c _ _ _ _

theorem nativeLongitudeSchwartzCutoff_tsupport_target (K : Representative) (sigma : E2 → ℝ)
    (hsigma : ContDiff ℝ ∞ sigma) (hc : HasCompactSupport sigma) (c : Circle) :
    tsupport (nativeLongitudeSchwartzCutoff K sigma hsigma hc c) ⊆
      (tubeArclengthSpatialChart K c).target :=
  arclengthSourceToSchwartz_tsupport_target K c _ _ _ _

theorem nativeLongitudeSchwartzCutoff_source (K : Representative) (sigma : E2 → ℝ)
    (hsigma : ContDiff ℝ ∞ sigma) (hc : HasCompactSupport sigma) (c : Circle) :
    arclengthSourceScalar K c (nativeLongitudeSchwartzCutoff K sigma hsigma hc c) =
      nativeLongitudeRadialScalar sigma c :=
  arclengthSourceScalar_sourceToSchwartz K c _ _ _ _

theorem nativeLongitudeSchwartzCutoff_tsupport_region (K : Representative) (sigma : E2 → ℝ)
    (hsigma : ContDiff ℝ ∞ sigma) (hc : HasCompactSupport sigma) (c : Circle) (R : ℝ)
    (hr : ∀ z ∈ tsupport sigma, ‖z‖ < R) :
    tsupport (nativeLongitudeSchwartzCutoff K sigma hsigma hc c) ⊆
      tubeArclengthSpatialRegion K c R :=
  arclengthSourceToSchwartz_tsupport_region K c R _ _ _ _
    (nativeLongitudeRadialScalar_tsupport_radius sigma c hr)

/-- A bounded source multiplier constructed as a genuine finite sum of the
proved actual longitude localizations. -/
def nativeRadialSourceMultiplier (K : Representative) (R : ℝ) (sigma : E2 → ℝ)
    (hsigma : ContDiff ℝ ∞ sigma) (hc : HasCompactSupport sigma) :
    WholeRegularSourceL2 K R →L[ℝ] WholeRegularSourceL2 K R :=
  ∑ c ∈ nativeLongitudePartitionIndices,
    arclengthSourceScalarMultiplier K c R (nativeLongitudeSchwartzCutoff K sigma hsigma hc c)
      (nativeLongitudeSchwartzCutoff_hasCompactSupport K sigma hsigma hc c)
      (nativeLongitudeSchwartzCutoff_tsupport_target K sigma hsigma hc c)

/-- The finite multiplier is literally the radial scalar on every original
whole-source L2 vector. -/
theorem nativeRadialSourceMultiplier_ae (K : Representative) (R : ℝ) (sigma : E2 → ℝ)
    (hsigma : ContDiff ℝ ∞ sigma) (hc : HasCompactSupport sigma) (U : WholeRegularSourceL2 K R) :
    nativeRadialSourceMultiplier K R sigma hsigma hc U =ᵐ[regularTubeSourceMeasure K R]
      fun x => sigma x.2 • U x := by
  let T (c : Circle) :=
    arclengthSourceScalarMultiplier K c R (nativeLongitudeSchwartzCutoff K sigma hsigma hc c)
      (nativeLongitudeSchwartzCutoff_hasCompactSupport K sigma hsigma hc c)
      (nativeLongitudeSchwartzCutoff_tsupport_target K sigma hsigma hc c) U
  have ht (c : Circle) : T c =ᵐ[regularTubeSourceMeasure K R]
      fun x => nativeLongitudeRadialScalar sigma c x • U x := by
    simpa only [nativeLongitudeSchwartzCutoff_source] using
      arclengthSourceScalarMultiplier_ae K c R (nativeLongitudeSchwartzCutoff K sigma hsigma hc c)
        (nativeLongitudeSchwartzCutoff_hasCompactSupport K sigma hsigma hc c)
        (nativeLongitudeSchwartzCutoff_tsupport_target K sigma hsigma hc c) U
  have h := (Lp.coeFn_finsetSum nativeLongitudePartitionIndices T).trans
    (eventuallyEq_sum fun c _ => ht c)
  simp only [nativeRadialSourceMultiplier,sum_apply]
  filter_upwards [h] with x hx
  rw [hx]
  simp only [Finset.sum_apply,← Finset.sum_smul,nativeLongitudeRadialScalar_sum]

/-- The finite sum of the genuine derivative commutators. -/
def nativeRadialSourceCommutator (K : Representative) (R : ℝ) (sigma : E2 → ℝ)
    (hsigma : ContDiff ℝ ∞ sigma) (hc : HasCompactSupport sigma) :
    WholeRegularSourceL2 K R →L[ℝ] WholeRegularSourceL2 K R :=
  ∑ c ∈ nativeLongitudePartitionIndices,
    arclengthSourceCutoffCommutator K c R (nativeLongitudeSchwartzCutoff K sigma hsigma hc c)
      (nativeLongitudeSchwartzCutoff_hasCompactSupport K sigma hsigma hc c)
      (nativeLongitudeSchwartzCutoff_tsupport_target K sigma hsigma hc c)

/-- Exact operator-output identity: the finite commutator is Clifford
multiplication by the actual source-frame derivative of the radial scalar. -/
theorem nativeRadialSourceCommutator_ae (K : Representative) (R : ℝ) (sigma : E2 → ℝ)
    (hsigma : ContDiff ℝ ∞ sigma) (hc : HasCompactSupport sigma) (U : WholeRegularSourceL2 K R) :
    nativeRadialSourceCommutator K R sigma hsigma hc U =ᵐ[regularTubeSourceMeasure K R]
      fun x => ∑ i : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (mvfderiv sourceModel (fun y : Source => sigma y.2) x (tubeCartesianSourceFrame K x i) • U x) := by
  let T (c : Circle) :=
    arclengthSourceCutoffCommutator K c R (nativeLongitudeSchwartzCutoff K sigma hsigma hc c)
      (nativeLongitudeSchwartzCutoff_hasCompactSupport K sigma hsigma hc c)
      (nativeLongitudeSchwartzCutoff_tsupport_target K sigma hsigma hc c) U
  have ht (c : Circle) : T c =ᵐ[regularTubeSourceMeasure K R]
      fun x => ∑ i : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (mvfderiv sourceModel (nativeLongitudeRadialScalar sigma c) x
          (tubeCartesianSourceFrame K x i) • U x) := by
    simpa only [nativeLongitudeSchwartzCutoff_source] using
      arclengthSourceCutoffCommutator_source_derivative_ae K c R
        (nativeLongitudeSchwartzCutoff K sigma hsigma hc c)
        (nativeLongitudeSchwartzCutoff_hasCompactSupport K sigma hsigma hc c)
        (nativeLongitudeSchwartzCutoff_tsupport_target K sigma hsigma hc c) U
  have h := (Lp.coeFn_finsetSum nativeLongitudePartitionIndices T).trans
    (eventuallyEq_sum fun c _ => ht c)
  simp only [nativeRadialSourceCommutator,sum_apply]
  filter_upwards [h] with x hx
  rw [hx]
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← map_sum,← Finset.sum_smul,nativeLongitudeRadialScalar_derivative_sum K sigma hsigma]

private theorem finset_pair_sum {ι E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    (s : Finset ι) (f : ι → E) (g : ι → F) :
    ∑ i ∈ s, (f i,g i) = (∑ i ∈ s, f i, ∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi,ih]
    rfl

/-- All actual longitude cutoffs assemble into one radial localization of
both components of a maximal graph pair, in the original native minimal graph.
The rational cover compatibility remains explicit. -/
theorem native_maximal_radial_source_mem_minimal
    (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R S : ℝ}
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
    (sigma : E2 → ℝ) (hsigma : ContDiff ℝ ∞ sigma) (hc : HasCompactSupport sigma)
    (hr : ∀ z ∈ tsupport sigma, ‖z‖ < R) :
    let Se := nativeRadialSourceMultiplier K R sigma hsigma hc
    let Ce := nativeRadialSourceCommutator K R sigma hsigma hc
    let W := wholeRegularCoverL2Map K hn ell z₀ b hR u
    let G := wholeRegularCoverL2Map K hn ell z₀ b hR g
    (nativeWholeSourceDescent K hn ell z₀ b hR (Se W),
      nativeWholeSourceDescent K hn ell z₀ b hR (Se G + Ce W)) ∈
      (minimalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph := by
  dsimp only
  have ht (c : Circle) := native_maximal_source_cutoff_mem_minimal K hn ell z₀ b c
    hR0 hR hRS A hA hreg q hcompat beta hbeta hcollar u g hw
    (nativeLongitudeSchwartzCutoff K sigma hsigma hc c)
    (nativeLongitudeSchwartzCutoff_hasCompactSupport K sigma hsigma hc c)
    (nativeLongitudeSchwartzCutoff_tsupport_region K sigma hsigma hc c R hr)
  have hsum := (minimalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph.sum_mem
    (fun c (_ : c ∈ nativeLongitudePartitionIndices) => ht c)
  rw [finset_pair_sum] at hsum
  simpa only [nativeRadialSourceMultiplier,nativeRadialSourceCommutator,sum_apply,
    map_sum,map_add,Finset.sum_add_distrib] using hsum

end KnotHolonomy.Dots.Development.FixedConeBridge
