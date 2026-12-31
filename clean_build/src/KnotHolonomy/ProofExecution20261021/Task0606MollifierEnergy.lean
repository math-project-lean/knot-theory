import KnotHolonomy.ProofExecution20261021.Task0606MollifiedGraph
import KnotHolonomy.ProofExecution20261021.Task0606MollifierFamily

/-!
Energy and strong Cauchy control for the SAME actual scalar mollifier family.
The original u has only the compact tensor identity; no derivative, spatial
membership, desired energy or domain regularity is supplied as an input.
The convolution theorems construct the L2 classes, and MollifiedGraph restores
the actual spatial graph and classical derivatives. Source-only until checked.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace ContDiff

namespace KnotHolonomy.ProofExecution20261021.Task0606MollifierEnergy
open Task0606TimeConvolution Task0606MollifierFamily Task0606MollifiedGraph

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Class of the SAME rho_n smoothing. -/
def smooth (n : ℕ) (v : TimeL2 H) : TimeL2 H :=
  pointConvolutionClass (rho n) (rho_continuous n) (rho_hasCompactSupport n) v

/-- Actual L2 derivative class, constructed using the signed derivative kernel. -/
def dtSmooth (n : ℕ) (v : TimeL2 H) : TimeL2 H :=
  pointConvolutionClass (deriv (rho n)) (rho_deriv_continuous n)
    (rho_deriv_hasCompactSupport n) v

/-- This is the class of A(u*rho_n), proved below from the actual graph,
not an independently assigned spatial output. -/
def spatialSmooth (n : ℕ) (u z : TimeL2 H) : TimeL2 H :=
  smooth n z + dtSmooth n u

private theorem smooth_ae (n : ℕ) (v : TimeL2 H) :
    smooth n v =ᵐ[volume] pointConvolution (rho n) v :=
  (pointConvolution_memLp (rho n) (rho_continuous n) (rho_hasCompactSupport n) v).coeFn_toLp

private theorem dtSmooth_ae (n : ℕ) (v : TimeL2 H) :
    dtSmooth n v =ᵐ[volume] pointConvolution (deriv (rho n)) v :=
  (pointConvolution_memLp (deriv (rho n)) (rho_deriv_continuous n)
    (rho_deriv_hasCompactSupport n) v).coeFn_toLp

private theorem spatialSmooth_ae (n : ℕ) (u z : TimeL2 H) :
    spatialSmooth n u z =ᵐ[volume]
      (fun t => pointConvolution (rho n) z t + pointConvolution (deriv (rho n)) u t) := by
  filter_upwards [Lp.coeFn_add (smooth n z) (dtSmooth n u), smooth_ae n z, dtSmooth_ae n u]
    with t ht hz hd
  change spatialSmooth n u z t =
    pointConvolution (rho n) z t + pointConvolution (deriv (rho n)) u t
  change (smooth n z + dtSmooth n u) t = smooth n z t + dtSmooth n u t at ht
  change smooth n z t = pointConvolution (rho n) z t at hz
  change dtSmooth n u t = pointConvolution (deriv (rho n)) u t at hd
  exact ht.trans (congrArg₂ (· + ·) hz hd)

/-- The actual classes really lie in the original spatial graph a.e. -/
theorem mollified_spatial_graph_ae
    (A : LinearPMap (RingHom.id ℝ) H H) (hA : IsSelfAdjoint A)
    (u z : TimeL2 H) (hweak : MinusTensorIdentity A u z) (n : ℕ) :
    ∀ᵐ t : ℝ, (smooth n u t, spatialSmooth n u z t) ∈ A.graph := by
  filter_upwards [smooth_ae n u, spatialSmooth_ae n u z] with t hu hg
  change smooth n u t = pointConvolution (rho n) u t at hu
  change spatialSmooth n u z t =
    pointConvolution (rho n) z t + pointConvolution (deriv (rho n)) u t at hg
  rw [hu, hg]
  exact mollified_graph_at A hA u z hweak (rho n) (rho_contDiff n) (rho_hasCompactSupport n) t

private theorem graph_pair_symmetry
    (A : LinearPMap (RingHom.id ℝ) H H) (hA : IsSelfAdjoint A)
    (x ax y ay : H) (hx : (x,ax) ∈ A.graph) (hy : (y,ay) ∈ A.graph) :
    ⟪x, ay⟫_ℝ = ⟪ax, y⟫_ℝ := by
  have hformal : A.IsFormalAdjoint A := by
    have ht := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at ht
    exact ht
  let tx : A.domain := ⟨x, LinearPMap.mem_domain_of_mem_graph hx⟩
  let ty : A.domain := ⟨y, LinearPMap.mem_domain_of_mem_graph hy⟩
  have hax : A tx = ax := A.mem_graph_snd_inj' (A.mem_graph tx) hx rfl
  have hay : A ty = ay := A.mem_graph_snd_inj' (A.mem_graph ty) hy rfl
  simpa only [hax, hay] using (hformal tx ty).symm

/-- Different-time spatial symmetry is differentiated in ONE time variable.
No graph norm manifold or graph-valued C-infinity construction is needed. -/
private theorem curve_classes_orthogonal
    (A : LinearPMap (RingHom.id ℝ) H H) (hA : IsSelfAdjoint A)
    (f g df dg : ℝ → H)
    (hgraph : ∀ t : ℝ, (f t,g t) ∈ A.graph)
    (hf : ∀ t : ℝ, HasDerivAt f (df t) t)
    (hg : ∀ t : ℝ, HasDerivAt g (dg t) t)
    (F D G : TimeL2 H) (hF : F =ᵐ[volume] f)
    (hD : D =ᵐ[volume] df) (hG : G =ᵐ[volume] g) : ⟪D,G⟫_ℝ = 0 := by
  have hcross (t : ℝ) : ⟪f t, dg t⟫_ℝ = ⟪df t,g t⟫_ℝ := by
    have he : (fun s : ℝ => ⟪f t,g s⟫_ℝ) = (fun s : ℝ => ⟪g t,f s⟫_ℝ) := by
      funext s
      exact graph_pair_symmetry A hA (f t) (g t) (f s) (g s) (hgraph t) (hgraph s)
    have hl := (hasDerivAt_const t (f t)).inner ℝ (hg t)
    have hr := (hasDerivAt_const t (g t)).inner ℝ (hf t)
    have hl' : HasDerivAt (fun s : ℝ => ⟪f t,g s⟫_ℝ) ⟪f t,dg t⟫_ℝ t := by
      simpa only [inner_zero_left, add_zero] using hl
    have hr' : HasDerivAt (fun s : ℝ => ⟪g t,f s⟫_ℝ) ⟪g t,df t⟫_ℝ t := by
      simpa only [inner_zero_left, add_zero] using hr
    rw [he] at hl'
    exact hl'.unique hr' |>.trans (real_inner_comm _ _)
  have hqae : (fun t : ℝ => ⟪F t,G t⟫_ℝ) =ᵐ[volume] (fun t : ℝ => ⟪f t,g t⟫_ℝ) := by
    filter_upwards [hF,hG] with t ht hgt
    exact congrArg₂ (inner ℝ) ht hgt
  have hcae : (fun t : ℝ => ⟪D t,G t⟫_ℝ) =ᵐ[volume] (fun t : ℝ => ⟪df t,g t⟫_ℝ) := by
    filter_upwards [hD,hG] with t ht hgt
    exact congrArg₂ (inner ℝ) ht hgt
  have hq : Integrable (fun t : ℝ => ⟪f t,g t⟫_ℝ) :=
    (L2.integrable_inner (𝕜 := ℝ) F G).congr hqae
  have hc : Integrable (fun t : ℝ => ⟪df t,g t⟫_ℝ) :=
    (L2.integrable_inner (𝕜 := ℝ) D G).congr hcae
  have hder (t : ℝ) : HasDerivAt (fun s : ℝ => ⟪f s,g s⟫_ℝ)
      (2 * ⟪df t,g t⟫_ℝ) t := by
    convert (hf t).inner ℝ (hg t) using 1
    rw [hcross t]
    ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hder (hc.const_mul 2) hq
  rw [integral_const_mul] at hz
  have hz0 : (∫ t : ℝ, ⟪df t,g t⟫_ℝ) = 0 := by linarith
  rw [L2.inner_def (𝕜 := ℝ), integral_congr_ae hcae, hz0]

private theorem spatial_curve_hasDerivAt
    (u z : TimeL2 H) (n : ℕ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => pointConvolution (rho n) z s + pointConvolution (deriv (rho n)) u s)
      (pointConvolution (deriv (rho n)) z t + pointConvolution (deriv (deriv (rho n))) u t) t := by
  exact (mollified_hasDerivAt z (rho n) (rho_contDiff n) (rho_hasCompactSupport n) t).add
    (mollified_hasDerivAt u (deriv (rho n)) (rho_deriv_contDiff n)
      (rho_deriv_hasCompactSupport n) t)

theorem mollified_orthogonal
    (A : LinearPMap (RingHom.id ℝ) H H) (hA : IsSelfAdjoint A)
    (u z : TimeL2 H) (hweak : MinusTensorIdentity A u z) (n : ℕ) :
    ⟪dtSmooth n u, spatialSmooth n u z⟫_ℝ = 0 := by
  apply curve_classes_orthogonal A hA
    (pointConvolution (rho n) u)
    (fun t => pointConvolution (rho n) z t + pointConvolution (deriv (rho n)) u t)
    (pointConvolution (deriv (rho n)) u)
    (fun t => pointConvolution (deriv (rho n)) z t +
      pointConvolution (deriv (deriv (rho n))) u t)
    (fun t => mollified_graph_at A hA u z hweak (rho n)
      (rho_contDiff n) (rho_hasCompactSupport n) t)
    (fun t => mollified_hasDerivAt u (rho n) (rho_contDiff n) (rho_hasCompactSupport n) t)
    (spatial_curve_hasDerivAt u z n)
    (smooth n u) (dtSmooth n u) (spatialSmooth n u z)
  · exact smooth_ae n u
  · exact dtSmooth_ae n u
  · exact spatialSmooth_ae n u z

/-- Both signs of the cylinder have the same split energy on the smoothing. -/
theorem mollified_plus_minus_energy
    (A : LinearPMap (RingHom.id ℝ) H H) (hA : IsSelfAdjoint A)
    (u z : TimeL2 H) (hweak : MinusTensorIdentity A u z) (n : ℕ) :
    ‖dtSmooth n u + spatialSmooth n u z‖ ^ 2 =
      ‖dtSmooth n u‖ ^ 2 + ‖spatialSmooth n u z‖ ^ 2 ∧
    ‖dtSmooth n u‖ ^ 2 + ‖spatialSmooth n u z‖ ^ 2 = ‖smooth n z‖ ^ 2 := by
  have ho := mollified_orthogonal A hA u z hweak n
  constructor
  · simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real ho
  · have hos : ⟪spatialSmooth n u z,dtSmooth n u⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans ho
    have he := norm_sub_sq_eq_norm_sq_add_norm_sq_real hos
    have hid : spatialSmooth n u z - dtSmooth n u = smooth n z := by
      change (smooth n z + dtSmooth n u) - dtSmooth n u = smooth n z
      abel
    rw [hid] at he
    linarith

private theorem difference_orthogonal
    (A : LinearPMap (RingHom.id ℝ) H H) (hA : IsSelfAdjoint A)
    (u z : TimeL2 H) (hweak : MinusTensorIdentity A u z) (n m : ℕ) :
    ⟪dtSmooth n u-dtSmooth m u,spatialSmooth n u z-spatialSmooth m u z⟫_ℝ = 0 := by
  let f : ℕ → ℝ → H := fun k => pointConvolution (rho k) u
  let g : ℕ → ℝ → H := fun k t =>
    pointConvolution (rho k) z t + pointConvolution (deriv (rho k)) u t
  let df : ℕ → ℝ → H := fun k => pointConvolution (deriv (rho k)) u
  let dg : ℕ → ℝ → H := fun k t =>
    pointConvolution (deriv (rho k)) z t + pointConvolution (deriv (deriv (rho k))) u t
  apply curve_classes_orthogonal A hA
    (fun t => f n t-f m t) (fun t => g n t-g m t)
    (fun t => df n t-df m t) (fun t => dg n t-dg m t)
    (fun t => A.graph.sub_mem
      (mollified_graph_at A hA u z hweak (rho n) (rho_contDiff n) (rho_hasCompactSupport n) t)
      (mollified_graph_at A hA u z hweak (rho m) (rho_contDiff m) (rho_hasCompactSupport m) t))
    (fun t => (mollified_hasDerivAt u (rho n) (rho_contDiff n) (rho_hasCompactSupport n) t).sub
      (mollified_hasDerivAt u (rho m) (rho_contDiff m) (rho_hasCompactSupport m) t))
    (fun t => (spatial_curve_hasDerivAt u z n t).sub (spatial_curve_hasDerivAt u z m t))
    (smooth n u-smooth m u) (dtSmooth n u-dtSmooth m u)
    (spatialSmooth n u z-spatialSmooth m u z)
  · filter_upwards [Lp.coeFn_sub (smooth n u) (smooth m u), smooth_ae n u, smooth_ae m u]
      with t ht hn hm
    exact ht.trans (congrArg₂ (·-·) hn hm)
  · filter_upwards [Lp.coeFn_sub (dtSmooth n u) (dtSmooth m u), dtSmooth_ae n u, dtSmooth_ae m u]
      with t ht hn hm
    exact ht.trans (congrArg₂ (·-·) hn hm)
  · filter_upwards [Lp.coeFn_sub (spatialSmooth n u z) (spatialSmooth m u z),
      spatialSmooth_ae n u z, spatialSmooth_ae m u z] with t ht hn hm
    exact ht.trans (congrArg₂ (·-·) hn hm)

/-- Exact same-family difference energy is the strong inverse-regularity control. -/
theorem mollified_difference_energy
    (A : LinearPMap (RingHom.id ℝ) H H) (hA : IsSelfAdjoint A)
    (u z : TimeL2 H) (hweak : MinusTensorIdentity A u z) (n m : ℕ) :
    ‖dtSmooth n u-dtSmooth m u‖ ^ 2 +
      ‖spatialSmooth n u z-spatialSmooth m u z‖ ^ 2 = ‖smooth n z-smooth m z‖ ^ 2 := by
  have ho := difference_orthogonal A hA u z hweak n m
  have hos : ⟪spatialSmooth n u z-spatialSmooth m u z,dtSmooth n u-dtSmooth m u⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans ho
  have he := norm_sub_sq_eq_norm_sq_add_norm_sq_real hos
  have hid : (spatialSmooth n u z-spatialSmooth m u z)-(dtSmooth n u-dtSmooth m u) =
      smooth n z-smooth m z := by
    change ((smooth n z+dtSmooth n u)-(smooth m z+dtSmooth m u))-
      (dtSmooth n u-dtSmooth m u) = smooth n z-smooth m z
    abel
  rw [hid] at he
  linarith

/-- The same actual rho family strongly approximates every original L2 class. -/
theorem smooth_tendsto (v : TimeL2 H) : Tendsto (fun n : ℕ => smooth n v) atTop (𝓝 v) :=
  pointConvolutionClass_tendsto rho rho_continuous rho_hasCompactSupport
    (Eventually.of_forall rho_nonneg) (Eventually.of_forall rho_integral_one) rho_support_tendsto v

private theorem difference_norm_controls
    (A : LinearPMap (RingHom.id ℝ) H H) (hA : IsSelfAdjoint A)
    (u z : TimeL2 H) (hweak : MinusTensorIdentity A u z) (n m : ℕ) :
    ‖dtSmooth n u-dtSmooth m u‖ ≤ ‖smooth n z-smooth m z‖ ∧
      ‖spatialSmooth n u z-spatialSmooth m u z‖ ≤ ‖smooth n z-smooth m z‖ := by
  have he := mollified_difference_energy A hA u z hweak n m
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith [sq_nonneg ‖spatialSmooth n u z-spatialSmooth m u z‖]
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith [sq_nonneg ‖dtSmooth n u-dtSmooth m u‖]

/-- Both missing outputs are strong Cauchy, without a weakly compact subsequence. -/
theorem mollified_outputs_cauchy
    (A : LinearPMap (RingHom.id ℝ) H H) (hA : IsSelfAdjoint A)
    (u z : TimeL2 H) (hweak : MinusTensorIdentity A u z) :
    CauchySeq (fun n : ℕ => dtSmooth n u) ∧
      CauchySeq (fun n : ℕ => spatialSmooth n u z) := by
  have hz : CauchySeq (fun n : ℕ => smooth n z) := (smooth_tendsto z).cauchySeq
  constructor
  · apply Metric.cauchySeq_iff.mpr
    intro eps heps
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz eps heps
    refine ⟨N, ?_⟩
    intro n hn m hm
    apply lt_of_le_of_lt _ (hN n hn m hm)
    simpa only [dist_eq_norm] using (difference_norm_controls A hA u z hweak n m).1
  · apply Metric.cauchySeq_iff.mpr
    intro eps heps
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz eps heps
    refine ⟨N, ?_⟩
    intro n hn m hm
    apply lt_of_le_of_lt _ (hN n hn m hm)
    simpa only [dist_eq_norm] using (difference_norm_controls A hA u z hweak n m).2

end Hilbert

section ActualFullEndpoint
open KnotHolonomy.ProofContracts20261013.AnalyticTarget
open KnotHolonomy.ProofContracts20261013.AnalyticCylinder
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs

/-- Literal original full spatial operator and original TargetY, same mollifiers. -/
theorem actual_full_difference_energy
    (m : ℕ) (hm : 2 ≤ m) (z0 : Circle)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m)
    (u z : TargetY m)
    (hweak : MinusTensorIdentity (targetFullMinimalHessian m hm z0 lambda) u z) (n k : ℕ) :
    ‖dtSmooth n u-dtSmooth k u‖ ^ 2 +
      ‖spatialSmooth n u z-spatialSmooth k u z‖ ^ 2 = ‖smooth n z-smooth k z‖ ^ 2 :=
  mollified_difference_energy (targetFullMinimalHessian m hm z0 lambda)
    (targetFullMinimal_isSelfAdjoint m hm z0 lambda) u z hweak n k

end ActualFullEndpoint
end KnotHolonomy.ProofExecution20261021.Task0606MollifierEnergy
