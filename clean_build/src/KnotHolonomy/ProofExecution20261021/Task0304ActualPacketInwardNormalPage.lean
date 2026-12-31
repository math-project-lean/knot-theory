import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketPolarCircleGerm
import KnotHolonomy.ProofExecution20261021.Task0304ExteriorCircleRealLift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.TietzeExtension
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
SOURCE ONLY: actual original-packet inward smooth normal field and uniform page.
One M407 call retains its full old conclusion and every SAME witness. Public
packet facts supply compactness, embedding/T2 and the closed-unit-ball bound.
At contact, actual chartwise Fermat proves that the position vector is normal.
The actual exterior real lift of SAME Gpolar, its physical inclusion and outward
push are retained, together with the real half-turn approximation on contact.
Tietze and real smooth approximation construct the smooth angle; the field is
its literal cos/sin combination of the SAME two smooth normal unit fields.
The embedded compact inward-page argument is used only after its inwardness
premise is actually proved. No standalone fragment kernel credit is asserted.
No exterior level avoidance, regular fibre, W, Gauss or core-completion claim.
This draft has not been elaborated, printed, probed, registered or run natively.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory AlgebraicTopology unitInterval Module InnerProductSpace
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPacketInwardNormalPage

open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304BallSafeDependentPacket
open Task0304BallSafeNormalTransitions
open Task0304ActualGeometricPathAvoidance
open Task0304ActualLocalMeridianFunctional
open Task0304ActualProductBallMeridianIso
open Task0304ActualWholeOverlapRelativeAgreement
open Task0304ActualGlobalMeridianFunctional
open Task0304ActualGlobalMeridianMonodromy
open Task0304ActualConvexMeridianCocycle
open Task0304ActualCechPartitionCircle
open Task0304ActualCircleCharacterRealization
open Task0304ActualPacketCircleMeridianMap
open Task0304ActualSameCirclePatchLog
open Task0304ActualCutoffCircleHomotopy
open Task0304ActualPacketNormalPlanes
open Task0304ActualNormalTotalSpace
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open Task0304BallSafePositiveNormalCircle
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Unknotting.SphereChart
open Task0304ActualSmoothNormalProjector

open scoped BigOperators
open Task0304ActualPacketSmoothNormalFrame

open Task0304ActualPacketCoherentPolarComparison


private theorem actual_radial_mem_normal_at_unit_contact
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X]
    (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ q : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i q))
    (hbound : ∀ q : X, ‖i q‖ ≤ 1)
    (p : X) (hcontact : ‖i p‖ = 1) :
    i p ∈ normalPlane X i p := by
  let d : OpenPartialHomeomorph X Plane := chartAt Plane p
  let q : Plane := d p
  let f : Plane → SphereChart.E4 := fun z => i (d.symm z)
  have hp : p ∈ d.source := mem_chart_source Plane p
  have hq : q ∈ d.target := d.map_source hp
  have hleft : d.symm q = p := d.left_inv hp
  have hfp : f q = i p := congrArg i hleft
  have hd : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X :=
    IsManifold.chart_mem_maximalAtlas p
  obtain ⟨_, hfamily⟩ := fixedChart_derivative_family X i hiSmooth hiImm d hd
  have hD := hfamily q hq
  have hDiff : DifferentiableAt ℝ f q :=
    differentiableAt_of_fderiv_injective hD.1
  have hRange : (fderiv ℝ f q).range = tangentPlane X i p := by
    simpa only [hleft] using hD.2
  have hmax : IsLocalMax (fun z : Plane => ‖f z‖ ^ 2) q := by
    change ∀ᶠ z in 𝓝 q, ‖f z‖ ^ 2 ≤ ‖f q‖ ^ 2
    exact Filter.Eventually.of_forall fun z => by
      rw [hfp, hcontact]
      have hb : ‖f z‖ ≤ 1 := hbound (d.symm z)
      simpa only [pow_two] using
        (mul_le_mul hb hb (norm_nonneg (f z)) zero_le_one)
  have hzero :
      (2 : ℝ) • ((innerSL ℝ (f q)).comp (fderiv ℝ f q)) = 0 := by
    simpa only [two_smul] using
      (hmax.hasFDerivAt_eq_zero hDiff.hasFDerivAt.norm_sq)
  have hinner (t : Plane) : inner ℝ (i p) ((fderiv ℝ f q) t) = 0 := by
    have hz := congrArg (fun L : Plane →L[ℝ] ℝ => L t) hzero
    change (2 : ℝ) * inner ℝ (f q) ((fderiv ℝ f q) t) = 0 at hz
    rw [hfp] at hz
    linarith
  change i p ∈ (tangentPlane X i p)ᗮ
  apply ((tangentPlane X i p).mem_orthogonal' (i p)).2
  intro v hv
  obtain ⟨t, ht⟩ := hRange.ge hv
  rw [← ht]
  exact hinner t


section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def normalPhase (s t : E) (a : ℝ) : E :=
  Real.cos (2 * Real.pi * a) • s + Real.sin (2 * Real.pi * a) • t

private theorem normalPhase_mem (N : Submodule ℝ E) (s t : E) (a : ℝ)
    (hs : s ∈ N) (ht : t ∈ N) : normalPhase s t a ∈ N := by
  dsimp only [normalPhase]
  exact N.add_mem (N.smul_mem _ hs) (N.smul_mem _ ht)

private theorem normalPhase_norm (s t : E) (a : ℝ)
    (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (hst : inner ℝ s t = 0) :
    ‖normalPhase s t a‖ = 1 := by
  have hss : inner ℝ s s = 1 := by
    rw [real_inner_self_eq_norm_sq, hs]
    norm_num
  have htt : inner ℝ t t = 1 := by
    rw [real_inner_self_eq_norm_sq, ht]
    norm_num
  have hts : inner ℝ t s = 0 := (real_inner_comm s t).trans hst
  have hself : inner ℝ (normalPhase s t a) (normalPhase s t a) = 1 := by
    simp only [normalPhase, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hss, htt, hst, hts]
    nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * a)]
  rw [real_inner_self_eq_norm_sq] at hself
  exact (sq_eq_sq₀ (norm_nonneg (normalPhase s t a))
    (show (0 : ℝ) ≤ 1 by norm_num)).mp (by simpa only [one_pow] using hself)

private theorem phase_coordinates (s t x : E) (L : ℝ)
    (hphase :
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
          (L : AddCircle (1 : ℝ)) : ℂ) =
        Complex.mk (inner ℝ s x) (inner ℝ t x)) :
    inner ℝ s x = Real.cos (2 * Real.pi * L) ∧
      inner ℝ t x = Real.sin (2 * Real.pi * L) := by
  have he :
      Complex.exp (((2 * Real.pi * L : ℝ) : ℂ) * Complex.I) =
        Complex.mk (inner ℝ s x) (inner ℝ t x) := by
    simpa only [AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp] using hphase
  constructor
  · simpa only [Complex.exp_ofReal_mul_I_re] using
      (congrArg Complex.re he).symm
  · simpa only [Complex.exp_ofReal_mul_I_im] using
      (congrArg Complex.im he).symm

private theorem normalPhase_inner_from_phase (s t x : E) (L a : ℝ)
    (hphase :
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
          (L : AddCircle (1 : ℝ)) : ℂ) =
        Complex.mk (inner ℝ s x) (inner ℝ t x)) :
    inner ℝ x (normalPhase s t a) = Real.cos (2 * Real.pi * (a - L)) := by
  obtain ⟨hs, ht⟩ := phase_coordinates s t x L hphase
  have hxs : inner ℝ x s = Real.cos (2 * Real.pi * L) :=
    (real_inner_comm s x).trans hs
  have hxt : inner ℝ x t = Real.sin (2 * Real.pi * L) :=
    (real_inner_comm t x).trans ht
  calc
    inner ℝ x (normalPhase s t a) =
        Real.cos (2 * Real.pi * a) * Real.cos (2 * Real.pi * L) +
          Real.sin (2 * Real.pi * a) * Real.sin (2 * Real.pi * L) := by
      simp only [normalPhase, inner_add_right, real_inner_smul_right, hxs, hxt]
    _ = Real.cos (2 * Real.pi * a - 2 * Real.pi * L) :=
      (Real.cos_sub _ _).symm
    _ = Real.cos (2 * Real.pi * (a - L)) := by
      congr 1
      ring

private theorem normalPhase_inward_of_actual_phase (s t x : E) (L a : ℝ)
    (hphase :
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
          (L : AddCircle (1 : ℝ)) : ℂ) =
        Complex.mk (inner ℝ s x) (inner ℝ t x))
    (hclose : |a - (L + (1 / 2 : ℝ))| < (1 / 8 : ℝ)) :
    inner ℝ x (normalPhase s t a) < 0 := by
  rw [normalPhase_inner_from_phase s t x L a hphase]
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hclose
  have hquarter : (1 / 4 : ℝ) < a - L := by linarith
  have hthreequarters : a - L < (3 / 4 : ℝ) := by linarith
  have hmulLo : 0 < Real.pi * ((a - L) - (1 / 4 : ℝ)) :=
    mul_pos Real.pi_pos (sub_pos.mpr hquarter)
  have hmulHi : 0 < Real.pi * ((3 / 4 : ℝ) - (a - L)) :=
    mul_pos Real.pi_pos (sub_pos.mpr hthreequarters)
  exact Real.cos_neg_of_pi_div_two_lt_of_lt
    (by nlinarith [hmulLo]) (by nlinarith [hmulHi])

end InnerProduct


private theorem normalPhase_contMDiff
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (a : X → ℝ) (s t : X → SphereChart.E4)
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ a)
    (hs : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ s)
    (ht : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ t) :
    ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞
      (fun p => normalPhase (s p) (t p) (a p)) := by
  have hangle : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun p => 2 * Real.pi * a p) :=
    contMDiff_const.mul ha
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ Real.cos := Real.contDiff_cos.contMDiff
  have hi : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ Real.sin := Real.contDiff_sin.contMDiff
  exact (((hc.comp hangle).smul hs).add ((hi.comp hangle).smul ht)).congr
    (fun p => rfl)

private theorem actual_packet_compact_embedding_bound
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    CompactSpace P.Sigma ∧ _root_.Topology.IsEmbedding P.iSigma ∧
      (∀ p : P.Sigma, ‖P.iSigma p‖ ≤ 1) := by
  have h0 := P.facts
  unfold ballSafePacketFacts at h0
  have h8 := h0.2.2.2.2.2.2.2.2
  have h16 := h8.2.2.2.2.2.2.2.2
  have h24 := h16.2.2.2.2.2.2.2.2
  have h32 := h24.2.2.2.2.2.2.2.2
  have h40 := h32.2.2.2.2.2.2.2.2
  have h48 := h40.2.2.2.2.2.2.2.2
  have h56 := h48.2.2.2.2.2.2.2.2
  have h64 := h56.2.2.2.2.2.2.2.2
  exact ⟨h64.2.1,h64.2.2.1,h64.2.2.2.2.2.2.2.2.2⟩

private theorem real_tietze_then_smooth_approx_eighth
    (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] [CompactSpace X] [T2Space X]
    (A : Set X) (hA : IsClosed A) (lamA : C(A, ℝ)) :
    ∃ lam : C(X, ℝ),
      (∀ p : A, lam p.val = lamA p) ∧
      ∃ lamInfinity : X → ℝ,
        ContMDiff (𝓡 2) 𝓘(ℝ) ∞ lamInfinity ∧
        ∀ p : X, |lamInfinity p - lam p| < (1 : ℝ) / 8 := by
  letI : NormalSpace X := inferInstance
  letI : SigmaCompactSpace X := inferInstance
  obtain ⟨lam, hrestrict⟩ := ContinuousMap.exists_restrict_eq hA lamA
  obtain ⟨lamInfinity, happrox, _hsupport⟩ :=
    lam.continuous.exists_contMDiff_approx (𝓡 2) (⊤ : ℕ∞)
      (show Continuous (fun _ : X => (1 : ℝ) / 8) from continuous_const)
      (show ∀ _ : X, 0 < (1 : ℝ) / 8 from fun _ => by norm_num)
  refine ⟨lam, ?_, (fun p => lamInfinity p), lamInfinity.contMDiff, ?_⟩
  · intro p
    exact congrArg (fun g : C(A, ℝ) => g p) hrestrict
  · intro p
    simpa only [dist_eq_norm, Real.norm_eq_abs] using happrox p

private theorem compact_uniform_inward_page_radius
    {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i nu : C(X,E))
    (hInside : ∀ p : X, ‖i p‖ ≤ 1)
    (hUnit : ∀ p : X, ‖nu p‖ = 1)
    (hInward : ∀ p : X, ‖i p‖ = 1 → ⟪i p,nu p⟫_ℝ < 0) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ p : X, ∀ t : ℝ, 0 < t → t < delta → ‖i p + t • nu p‖ < 1 := by
  classical
  let a : X → ℝ := fun p => 1 - ‖i p‖ ^ 2
  let b : X → ℝ := fun p => ⟪i p,nu p⟫_ℝ
  let q : X → ℝ := fun p => max (a p) (-b p)
  have ha_nonneg (p : X) : 0 ≤ a p := by
    dsimp [a]
    nlinarith [norm_nonneg (i p), hInside p]
  have hq : Continuous q := by
    dsimp [q,a,b]
    exact (continuous_const.sub (i.continuous.norm.pow 2)).max
      (i.continuous.inner nu.continuous).neg
  have hq_pos (p : X) : 0 < q p := by
    by_cases ha : 0 < a p
    · exact lt_of_lt_of_le ha (le_max_left _ _)
    · have ha_zero : a p = 0 :=
        le_antisymm (le_of_not_gt ha) (ha_nonneg p)
      have hip : ‖i p‖ = 1 := by
        dsimp [a] at ha_zero
        nlinarith [norm_nonneg (i p), hInside p]
      have hb : b p < 0 := hInward p hip
      exact lt_of_lt_of_le (neg_pos.mpr hb) (le_max_right _ _)
  obtain ⟨m,hm,hm_all⟩ := isCompact_univ.exists_forall_le' hq.continuousOn
    (fun p _ => hq_pos p)
  refine ⟨min 1 (m / 4), lt_min zero_lt_one (by linarith), ?_⟩
  intro p t ht htd
  have ht_one : t < 1 := lt_of_lt_of_le htd (min_le_left _ _)
  have ht_m : t < m / 4 := lt_of_lt_of_le htd (min_le_right _ _)
  have hm_q : m ≤ max (a p) (-b p) := hm_all p (mem_univ p)
  have hb_bound : b p ≤ 1 := by
    exact (real_inner_le_norm (i p) (nu p)).trans (by simpa [hUnit p] using hInside p)
  have hi_sq : ‖i p‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (i p), hInside p]
  have h_expansion : ‖i p + t • nu p‖ ^ 2 =
      ‖i p‖ ^ 2 + 2 * t * b p + t ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht, hUnit p]
    dsimp [b]
    ring
  have h_quadratic : ‖i p‖ ^ 2 + 2 * t * b p + t ^ 2 < 1 := by
    rcases le_max_iff.mp hm_q with ha | hb
    · have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht.le (by linarith)
      have h2 : 0 ≤ t * (1 - b p) := mul_nonneg ht.le (by linarith)
      dsimp [a] at ha
      nlinarith
    · have h1 : 0 < t * (2 * m - t) := mul_pos ht (by linarith)
      have h2 : 0 ≤ t * (-b p - m) := mul_nonneg ht.le (by linarith)
      nlinarith
  rw [← h_expansion] at h_quadratic
  nlinarith [norm_nonneg (i p + t • nu p)]


/-- Internal actual-input construction. Every geometric/phase premise below is
supplied by the SAME M407 witnesses in the only public consumer. -/
private theorem actual_exterior_lift_inward_page
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] [CompactSpace X] [T2Space X]
    (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (hInside : ∀ p : X, ‖i p‖ ≤ 1)
    (K : Set SphereChart.E4) (hK : ∀ x ∈ K, ‖x‖ ≤ 1)
    (epsilonTube : ℝ) (hEpsilon : 0 < epsilonTube)
    (sInfinity tInfinity : X → SphereChart.E4)
    (hsSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity)
    (htSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity)
    (hsNormal : ∀ p : X, sInfinity p ∈ normalPlane X i p ∧ ‖sInfinity p‖ = 1)
    (htNormal : ∀ p : X, tInfinity p ∈ normalPlane X i p ∧
      ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0)
    (psi : C(unitNormalTotalSpace X i,Circle))
    (hPsi : ∀ v : unitNormalTotalSpace X i,
      (psi v : ℂ) = Complex.mk ⟪sInfinity v.val.1,v.val.2⟫_ℝ
        ⟪tInfinity v.val.1,v.val.2⟫_ℝ)
    (phi : C(unitNormalTotalSpace X i,AddCircle (1 : ℝ)))
    (hPhi : ∀ v : unitNormalTotalSpace X i,
      phi v = (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm (psi v))
    (Ejoint : C((Set.Ioo (0 : ℝ) epsilonTube) × unitNormalTotalSpace X i,
      ULift.{u} {x : SphereChart.E4 // x ∉ K}))
    (hJointFormula : ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × unitNormalTotalSpace X i,
      (Ejoint rv).down.val = i rv.2.val.1 + rv.1.val • rv.2.val.2)
    (Gpolar : C(ULift.{u} {x : SphereChart.E4 // x ∉ K},AddCircle (1 : ℝ)))
    (hNear : ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × unitNormalTotalSpace X i,
      (rv.1 : ℝ) < epsilonTube / 4 → Gpolar (Ejoint rv) = phi rv.2) :
    let Contact : Set X := {p | ‖i p‖ = 1}
    let Outside : Type u := ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖}
    ∃ outIncl : C(Outside,ULift.{u} {x : SphereChart.E4 // x ∉ K}),
      (∀ x : Outside, (outIncl x).down.val = x.down.val) ∧
    ∃ L : C(Outside,ℝ),
      (∀ x : Outside, (L x : AddCircle (1 : ℝ)) = Gpolar (outIncl x)) ∧
    ∃ push : C(Contact,Outside),
      (∀ p : Contact, (push p).down.val = (1 + epsilonTube / 8) • i p.val) ∧
    ∃ angleInfinity : X → ℝ,
      ContMDiff (𝓡 2) 𝓘(ℝ) ∞ angleInfinity ∧
      (∀ p : Contact,
        |angleInfinity p.val - (L (push p) + (1 / 2 : ℝ))| < (1 / 8 : ℝ)) ∧
      let nuInward : X → SphereChart.E4 := fun p =>
        Real.cos (2 * Real.pi * angleInfinity p) • sInfinity p +
          Real.sin (2 * Real.pi * angleInfinity p) • tInfinity p
      ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ nuInward ∧
      (∀ p : X, nuInward p ∈ normalPlane X i p ∧ ‖nuInward p‖ = 1) ∧
      (∀ p : X, ‖i p‖ = 1 → ⟪i p,nuInward p⟫_ℝ < 0) ∧
      ∃ delta : ℝ, 0 < delta ∧ delta < epsilonTube / 4 ∧
        ∀ p : X, ∀ t : ℝ, 0 < t → t < delta → ‖i p + t • nuInward p‖ < 1 := by
  classical
  let Contact : Set X := {p | ‖i p‖ = 1}
  let Outside : Type u := ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖}
  let Z : Type u := ULift.{u} {x : SphereChart.E4 // x ∉ K}
  have hExteriorOff (x : Outside) : x.down.val ∉ K := by
    intro hx
    exact (not_le_of_gt x.down.property) (hK x.down.val hx)
  let outIncl : C(Outside,Z) :=
    { toFun := fun x => ULift.up ⟨x.down.val,hExteriorOff x⟩
      continuous_toFun := by
        have hc : Continuous (fun x : Outside => x.down.val) :=
          continuous_subtype_val.comp continuous_uliftDown
        exact continuous_uliftUp.comp (hc.subtype_mk hExteriorOff) }
  have hOutIncl (x : Outside) : (outIncl x).down.val = x.down.val := rfl
  obtain ⟨L,hL⟩ :=
    (Task0304ExteriorCircleRealLift.exterior_circle_real_lift.{u}).2 (Gpolar.comp outIncl)
  have hRadial (p : Contact) : i p.val ∈ normalPlane X i p.val :=
    actual_radial_mem_normal_at_unit_contact X i hiSmooth hiImm hInside p.val p.property
  let outward : Contact → unitNormalTotalSpace X i := fun p =>
    ⟨(p.val,i p.val),hRadial p,p.property⟩
  let radius : Set.Ioo (0 : ℝ) epsilonTube :=
    ⟨epsilonTube / 8, by constructor <;> linarith⟩
  have hRadiusQuarter : (radius : ℝ) < epsilonTube / 4 := by
    dsimp [radius]
    linarith
  have hPushExterior (p : Contact) : 1 < ‖(1 + epsilonTube / 8) • i p.val‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith),p.property,mul_one]
    linarith
  let push : C(Contact,Outside) :=
    { toFun := fun p => ULift.up ⟨(1 + epsilonTube / 8) • i p.val,hPushExterior p⟩
      continuous_toFun := by
        have hscale : Continuous (fun _ : Contact => (1 + epsilonTube / 8 : ℝ)) :=
          continuous_const
        have hipull : Continuous (fun p : Contact => i p.val) :=
          hiSmooth.continuous.comp continuous_subtype_val
        have hc : Continuous (fun p : Contact => (1 + epsilonTube / 8) • i p.val) :=
          (hscale.smul hipull).congr (fun p => rfl)
        exact continuous_uliftUp.comp (hc.subtype_mk hPushExterior) }
  have hPush (p : Contact) :
      (push p).down.val = (1 + epsilonTube / 8) • i p.val := rfl
  have hPushE (p : Contact) : outIncl (push p) = Ejoint (radius,outward p) := by
    apply ULift.ext
    apply Subtype.ext
    change (1 + epsilonTube / 8) • i p.val = (Ejoint (radius,outward p)).down.val
    rw [hJointFormula]
    change (1 + epsilonTube / 8) • i p.val = i p.val + (epsilonTube / 8) • i p.val
    rw [add_smul,one_smul]
  have hLphase (p : Contact) : (L (push p) : AddCircle (1 : ℝ)) = phi (outward p) := by
    calc
      (L (push p) : AddCircle (1 : ℝ)) = Gpolar (outIncl (push p)) := hL (push p)
      _ = Gpolar (Ejoint (radius,outward p)) := congrArg Gpolar (hPushE p)
      _ = phi (outward p) := hNear (radius,outward p) hRadiusQuarter
  have hActualPhase (p : Contact) :
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
          (L (push p) : AddCircle (1 : ℝ)) : ℂ) =
        Complex.mk ⟪sInfinity p.val,i p.val⟫_ℝ ⟪tInfinity p.val,i p.val⟫_ℝ := by
    have hc : AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
        (L (push p) : AddCircle (1 : ℝ)) = psi (outward p) := by
      rw [hLphase p,hPhi (outward p)]
      exact (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).apply_symm_apply _
    exact (congrArg (fun z : Circle => (z : ℂ)) hc).trans (hPsi (outward p))
  have hContactClosed : IsClosed Contact :=
    isClosed_eq hiSmooth.continuous.norm continuous_const
  let lambdaContact : C(Contact,ℝ) :=
    { toFun := fun p => L (push p) + (1 / 2 : ℝ)
      continuous_toFun := (L.continuous.comp push.continuous).add continuous_const }
  obtain ⟨lambda,hRestrict,angleInfinity,hAngleSmooth,hAngleApprox⟩ :=
    real_tietze_then_smooth_approx_eighth X Contact hContactClosed lambdaContact
  have hAngleContact (p : Contact) :
      |angleInfinity p.val - (L (push p) + (1 / 2 : ℝ))| < (1 / 8 : ℝ) := by
    change |angleInfinity p.val - lambdaContact p| < (1 / 8 : ℝ)
    rw [← hRestrict p]
    exact hAngleApprox p.val
  let nuInward : X → SphereChart.E4 := fun p =>
    normalPhase (sInfinity p) (tInfinity p) (angleInfinity p)
  have hNuSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ nuInward :=
    normalPhase_contMDiff X angleInfinity sInfinity tInfinity hAngleSmooth hsSmooth htSmooth
  have hNuNormal (p : X) : nuInward p ∈ normalPlane X i p ∧ ‖nuInward p‖ = 1 := by
    exact ⟨normalPhase_mem _ _ _ _ (hsNormal p).1 (htNormal p).1,
      normalPhase_norm _ _ _ (hsNormal p).2 (htNormal p).2.1 (htNormal p).2.2⟩
  have hNuInward (p : X) (hp : ‖i p‖ = 1) : ⟪i p,nuInward p⟫_ℝ < 0 := by
    let pc : Contact := ⟨p,hp⟩
    exact normalPhase_inward_of_actual_phase (sInfinity p) (tInfinity p) (i p)
      (L (push pc)) (angleInfinity p) (hActualPhase pc) (hAngleContact pc)
  let iMap : C(X,SphereChart.E4) := ⟨i,hiSmooth.continuous⟩
  let nuMap : C(X,SphereChart.E4) := ⟨nuInward,hNuSmooth.continuous⟩
  obtain ⟨delta0,hDelta0,hPage⟩ := compact_uniform_inward_page_radius iMap nuMap hInside
    (fun p => (hNuNormal p).2) hNuInward
  let delta : ℝ := min (delta0 / 2) (epsilonTube / 8)
  have hDelta : 0 < delta := lt_min (by linarith) (by linarith)
  have hDeltaQuarter : delta < epsilonTube / 4 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hPageSmall (p : X) (t : ℝ) (ht : 0 < t) (htd : t < delta) :
      ‖i p + t • nuInward p‖ < 1 := by
    apply hPage p t ht
    exact lt_of_lt_of_le htd (le_trans (min_le_left _ _) (by linarith))
  exact ⟨outIncl,hOutIncl,L,hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,
    hNuSmooth,hNuNormal,hNuInward,delta,hDelta,hDeltaQuarter,hPageSmall⟩

-- M420_PUBLIC_DECLARATION_BEGIN
theorem ball_safe_packet_actual_inward_normal_page :
∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
          (c : Plane ≃L[ℝ] ℂ)
          (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
          (w : ClassicalSliceWitness.{u} (targetKnot m))
          (P : BallSafeChosenPacket m hm h2 w),
          ∃ cSigma : ChartedSpace Plane P.Sigma,
            letI : ChartedSpace Plane P.Sigma := cSigma
            ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
              letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
              ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
              (∀ p : P.Sigma, Injective
                (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
              ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
                (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
                C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
                (∀ d1 ∈ C, ∀ d2 ∈ C,
                  ∀ y ∈ (d1.symm.trans d2).source,
                    0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
                ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
                  ∃ hZero : ∀ p : P.Sigma, ∀ y ∈ (A p).E.source,
                      y ∈ P.K ↔ ((A p).E y).2 = 0,
                    (∀ p q : P.Sigma,
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A q).E P.K
                        (hZero q) (fun _ hx => hx.2) =
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A p).E P.K
                        (hZero p) (fun _ hx => hx.1)) ∧
                    ∃ mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ,
                      ∃ F : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ)),
(
(
(((∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
                                              (gamma : Path x x) (Gamma : C(I, ℝ)),
                                              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                                              Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ)) ∧
                                            ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                                              mu (((H1ZFunctor.{u}).map (TopCat.ofHom
                                                  (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D))).hom
                                                (loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D))) = 1 ∧
                                              let gamma := (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D).map
                                                (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D).continuous
                                              ∀ (r : ℝ) (hr : F (gamma 0) = (r : AddCircle (1 : ℝ))),
                                                let Gamma := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
                                                  (F.comp gamma.toContinuousMap) r hr
                                                Gamma 0 = r ∧
                                                  (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) ∧
                                                  Gamma 1 - r = 1) ∧
                        ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                          let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
                            (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
                              ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
                                (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
                          ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
                            ∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
                              (h y : AddCircle (1 : ℝ)) =
                                F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
(∀ p : P.Sigma, Module.finrank ℝ (normalPlane P.Sigma P.iSigma p) = 2) ∧
(∀ p : P.Sigma, (normalProjector P.Sigma P.iSigma p).range =
  normalPlane P.Sigma P.iSigma p) ∧
Continuous (fun p : P.Sigma => normalProjector P.Sigma P.iSigma p) ∧
∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
  let T : Type := ↥(Metric.ball a D.ρ)
  let R : Type := BoundedRadius D.η
  let r0 : R := ⟨D.η / 2, by constructor <;> linarith [D.normal_positive]⟩
  let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
      ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
        (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
  ∃ J : ((T × R) × AddCircle (1 : ℝ)) ≃ₜ
      ULift.{u} (PuncturedPatch c (A p).E P.K a D),
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)),
      J (b,z) = ULift.up
        ((puncturedPatchHomeomorph c (A p).E P.K (hZero p) a D).symm
          (b.1,(puncturedDiskPolar D.η).symm
            ((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)) z,b.2)))) ∧
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)), theta (J (b,z)) = z) ∧
    ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
      (∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
        (h y : AddCircle (1 : ℝ)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
      ∃ k : C(T, ℝ),
        (∀ v : T, k v = h (J ((v,r0),0))) ∧
      (∀ v : T, (k v : AddCircle (1 : ℝ)) =
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
      (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
          (F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) =
            ((h (J ((v,r),z)) - k v : ℝ) : AddCircle (1 : ℝ))) ∧
      ∃ H : C(I × ((T × R) × AddCircle (1 : ℝ)), AddCircle (1 : ℝ)),
        (∀ (t : I) (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (t,((v,r),z)) =
            F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
              (((t : ℝ) * (h (J ((v,r),z)) - k v) : ℝ) : AddCircle (1 : ℝ))) ∧
        (∀ (b : T × R) (z : AddCircle (1 : ℝ)), H (0,(b,z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J (b,z)))) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)), H (1,((v,r),z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r),z)) - z = (k v : AddCircle (1 : ℝ))) ∧
        (∀ (t : I) (v : T), H (t,((v,r0),0)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
        (∀ (v : T) (r : R) (z w : AddCircle (1 : ℝ)),
          H (1,((v,r),z+w)) = H (1,((v,r),z)) + w) ∧
        (∀ (v : T) (r1 r2 : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r1),z)) = H (1,((v,r2),z)))
) ∧
let columns : SphereChart.E4 → SphereChart.E4 → Plane →L[ℝ] SphereChart.E4 :=
  fun a b =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight a +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight b
let detTN : OpenPartialHomeomorph P.Sigma Plane → P.Sigma →
    SphereChart.E4 → SphereChart.E4 → ℝ := fun d p a b =>
  LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun z : Plane => P.iSigma (d.symm z)) (d p)).comp
        (ContinuousLinearMap.fst ℝ Plane Plane) +
        (columns a b).comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap
∃ (oN : (p : P.Sigma) → Orientation ℝ (normalPlane P.Sigma P.iSigma p) (Fin 2))
    (quarterTurn : P.Sigma → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (R : C(Circle × normalTotalSpace P.Sigma P.iSigma, normalTotalSpace P.Sigma P.iSigma))
    (Ru : C(Circle × unitNormalTotalSpace P.Sigma P.iSigma, unitNormalTotalSpace P.Sigma P.iSigma)),
(Continuous quarterTurn ∧
  (∀ (p : P.Sigma) (d : OpenPartialHomeomorph P.Sigma Plane), d ∈ C → p ∈ d.source →
    ∀ b : Basis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
      b.orientation = oN p ↔ 0 < detTN d p (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ (p : P.Sigma) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
    b.toBasis.orientation = oN p →
      quarterTurn p = InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
        InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ p : P.Sigma, (quarterTurn p).comp (quarterTurn p) = -(normalProjector P.Sigma P.iSigma p) ∧
    (quarterTurn p).range = normalPlane P.Sigma P.iSigma p ∧
    (∀ v ∈ tangentPlane P.Sigma P.iSigma p, quarterTurn p v = 0) ∧
    (∀ v w : SphereChart.E4, ⟪quarterTurn p v,w⟫_ℝ = -⟪v,quarterTurn p w⟫_ℝ) ∧
    (∀ v ∈ normalPlane P.Sigma P.iSigma p, ‖quarterTurn p v‖ = ‖v‖)) ∧
  (∀ (z : Circle) (v : normalTotalSpace P.Sigma P.iSigma),
    normalProjection P.Sigma P.iSigma (R (z,v)) = normalProjection P.Sigma P.iSigma v ∧
    (R (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    ‖(R (z,v)).val.2‖ = ‖v.val.2‖) ∧
  (∀ v : normalTotalSpace P.Sigma P.iSigma, R (1,v) = v) ∧
  (∀ (z w : Circle) (v : normalTotalSpace P.Sigma P.iSigma), R (z*w,v) = R (z,R (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : normalTotalSpace P.Sigma P.iSigma => R (z,v))) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma (Ru (z,v)) = unitNormalProjection P.Sigma P.iSigma v ∧
    (Ru (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    R (z,⟨v.val,v.property.1⟩) = ⟨(Ru (z,v)).val,(Ru (z,v)).property.1⟩) ∧
  (∀ v : unitNormalTotalSpace P.Sigma P.iSigma, Ru (1,v) = v) ∧
  (∀ (z w : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z*w,v) = Ru (z,Ru (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : unitNormalTotalSpace P.Sigma P.iSigma => Ru (z,v))) ∧
  (∀ (v w : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma v = unitNormalProjection P.Sigma P.iSigma w →
      ∃! z : Circle, Ru (z,v) = w) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z,v) = v ↔ z = 1)) ∧
let cMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    Complex.basisOneI c.toLinearEquiv.toLinearMap
let δc : ℝ := cMatrix.det
let «σ» : ℤ := if 0 < δc then 1 else -1
δc ≠ 0 ∧ («σ» = 1 ∨ «σ» = -1) ∧
∃ (muG : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ)
  (G : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ))),
  (∀ y, G y = «σ» • F y) ∧
  (∀ z, muG z = «σ» * mu z) ∧
  LinearMap.ker muG = LinearMap.ker mu ∧
  (∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
      (gamma : Path x x) (Gamma : C(I, ℝ)),
    (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
      Gamma 1 - Gamma 0 = (muG (loopClassZ gamma) : ℝ)) ∧
  (
  ∀ (p : P.Sigma) (D : ProductBallData c (A p).E (0 : Plane)),
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∀ (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
        b.toBasis.orientation = oN p →
        ∀ ε : ℝ, 0 < ε → ε < ε0 →
          ∃ nu : C(Circle, PuncturedPatch c (A p).E P.K (0 : Plane) D),
            (∀ z : Circle, (nu z).val = P.iSigma p + ε •
              ((z : ℂ).re • (b 0 : SphereChart.E4) +
                (z : ℂ).im • (b 1 : SphereChart.E4))) ∧
            quarterTurn p (b 0 : SphereChart.E4) = (b 1 : SphereChart.E4) ∧
            ∃ v0 : unitNormalTotalSpace P.Sigma P.iSigma,
              v0.val.1 = p ∧ v0.val.2 = (b 0 : SphereChart.E4) ∧
              (∀ z : Circle,
                (nu z).val = P.iSigma p + ε • (Ru (z,v0)).val.2 ∧
                (nu z).val = P.iSigma p + ε •
                  (R (z,⟨v0.val,v0.property.1⟩)).val.2) ∧
            let localGamma := (positiveLoop.map nu.continuous).map
              (continuous_uliftUp (X := PuncturedPatch c (A p).E P.K (0 : Plane) D))
            let gamma := localGamma.map
              (globalPuncturedPatchInclusion.{u} c (A p).E P.K (0 : Plane) D).continuous
            loopClassZ localGamma = «σ» • loopClassZ
              (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) (0 : Plane) D) ∧
            mu (loopClassZ gamma) = «σ» ∧ muG (loopClassZ gamma) = 1 ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                Gamma 1 - Gamma 0 = («σ» : ℝ)) ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
                Gamma 1 - Gamma 0 = 1)
  ) ∧
let N := normalTotalSpace P.Sigma P.iSigma
let T : N → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
∃ (epsilonTube : ℝ) (hEpsilonTube : 0 < epsilonTube),
  let D : Set N := {z | ‖z.val.2‖ < epsilonTube}
  ∃ hU : IsOpen (T '' D),
    let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
    ∃ H : D ≃ₜ U,
      (∀ z : D, (H z).val = T z.val) ∧
      let piTube : U → P.Sigma := fun y => (H.symm y).val.val.1
      let nuTube : U → SphereChart.E4 := fun y => (H.symm y).val.val.2
      ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞ piTube ∧
      ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞ nuTube ∧
      (∀ y : U, nuTube y ∈ normalPlane P.Sigma P.iSigma (piTube y) ∧
        ‖nuTube y‖ < epsilonTube ∧ P.iSigma (piTube y) + nuTube y = y.val) ∧
      (∀ p : P.Sigma, ∃ hp : ‖(0 : SphereChart.E4)‖ < epsilonTube,
        let zp : D := ⟨⟨(p,0),(normalPlane P.Sigma P.iSigma p).zero_mem⟩,hp⟩
        (H zp).val = P.iSigma p ∧ piTube (H zp) = p ∧ nuTube (H zp) = 0) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ Set.range P.iSigma) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ P.K) ∧
      let Y := unitNormalTotalSpace P.Sigma P.iSigma
      let circleTime : ℝ → Circle := fun t =>
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          (t : AddCircle (1 : ℝ))
      let rho : ℝ → Y → Y := fun t v => Ru (circleTime t,v)
      Continuous (fun tv : ℝ × Y => rho tv.1 tv.2) ∧
      (∀ v : Y, rho 0 v = v) ∧
      (∀ s t : ℝ, ∀ v : Y, rho (s+t) v = rho s (rho t v)) ∧
      (∀ v : Y, rho 1 v = v) ∧
      (
      ∀ (r : ℝ), 0 < r → r < epsilonTube →
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + r • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
      ) ∧
      let rAnchor : Set.Ioo (0 : ℝ) epsilonTube :=
        ⟨epsilonTube / 2, by constructor <;> linarith⟩
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + (rAnchor : ℝ) • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  (
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
                  ) ∧
          ∃ unitNu : C(P.Sigma,Y),
            (∀ p : P.Sigma, (unitNu p).val = (p,sInfinity p)) ∧
          ∃ b : C(P.Sigma,ℝ),
            (∀ p : P.Sigma, (b p : AddCircle (1 : ℝ)) = g (unitNu p)) ∧
          ∃ psi : C(Y,Circle),
            (∀ v : Y, (psi v : ℂ) =
              Complex.mk ⟪sInfinity v.val.1,v.val.2⟫_ℝ
                ⟪tInfinity v.val.1,v.val.2⟫_ℝ) ∧
          ∃ phi : C(Y,AddCircle (1 : ℝ)),
            (∀ v : Y, phi v =
              (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm (psi v)) ∧
            (∀ p : P.Sigma, phi (unitNu p) = 0) ∧
            (∀ (t : ℝ) (v : Y), phi (rho t v) = (t : AddCircle (1 : ℝ)) + phi v) ∧
            (∀ v : Y, phi v = g v - (b v.val.1 : AddCircle (1 : ℝ))) ∧
          ∃ Ejoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,
              ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (Ejoint rv).down.val = P.iSigma rv.2.val.1 + rv.1.val • rv.2.val.2) ∧
            (∀ v : Y, Ejoint (rAnchor,v) = E v) ∧
          ∃ Djoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,ℝ),
            (
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              phi rv.2 = G (Ejoint rv) + (Djoint rv : AddCircle (1 : ℝ))
            ) ∧
          let Z := ULift.{u} {x : SphereChart.E4 // x ∉ P.K}
          let Cinner : Set SphereChart.E4 :=
            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
              {z : P.Sigma × SphereChart.E4 |
                z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 2}
          IsCompact Cinner ∧ IsClosed Cinner ∧ Cinner ⊆ (T '' D) ∧
          ∃ B : C(Z,ℝ),
            (∀ x : Z, x.down.val ∉ Cinner → B x = 0) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              B (Ejoint rv) =
                max 0 (min 1 ((epsilonTube / 2 - (rv.1 : ℝ)) / (epsilonTube / 4))) *
                  Djoint rv) ∧
          ∃ Gpolar : C(Z,AddCircle (1 : ℝ)),
            (∀ x : Z, Gpolar x = G x + (B x : AddCircle (1 : ℝ))) ∧
            (∀ x : Z, x.down.val ∉ Cinner → Gpolar x = G x) ∧
          ∃ hom : ContinuousMap.Homotopy G Gpolar,
            (∀ sx : I × Z, hom sx = G sx.2 +
              (((sx.1 : ℝ) * B sx.2 : ℝ) : AddCircle (1 : ℝ))) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → Gpolar (Ejoint rv) = phi rv.2) ∧
          ∃ PsiPolar : C(Z,Circle),
            (∀ x : Z, PsiPolar x =
              AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (Gpolar x)) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → PsiPolar (Ejoint rv) = psi rv.2) ∧
           let Contact : Set P.Sigma := {p | ‖P.iSigma p‖ = 1}
           let Outside : Type u := ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖}
           ∃ outIncl : C(Outside,Z),
             (∀ x : Outside, (outIncl x).down.val = x.down.val) ∧
           ∃ L : C(Outside,ℝ),
             (∀ x : Outside, (L x : AddCircle (1 : ℝ)) = Gpolar (outIncl x)) ∧
           ∃ push : C(Contact,Outside),
             (∀ p : Contact,
               (push p).down.val = (1 + epsilonTube / 8) • P.iSigma p.val) ∧
           ∃ angleInfinity : P.Sigma → ℝ,
             ContMDiff (𝓡 2) 𝓘(ℝ) ∞ angleInfinity ∧
             (∀ p : Contact,
               |angleInfinity p.val - (L (push p) + (1 / 2 : ℝ))| < (1 / 8 : ℝ)) ∧
             let nuInward : P.Sigma → SphereChart.E4 := fun p =>
               Real.cos (2 * Real.pi * angleInfinity p) • sInfinity p +
                 Real.sin (2 * Real.pi * angleInfinity p) • tInfinity p
             ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ nuInward ∧
             (∀ p : P.Sigma,
               nuInward p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖nuInward p‖ = 1) ∧
             (∀ p : P.Sigma, ‖P.iSigma p‖ = 1 → ⟪P.iSigma p,nuInward p⟫_ℝ < 0) ∧
             ∃ delta : ℝ, 0 < delta ∧ delta < epsilonTube / 4 ∧
               ∀ p : P.Sigma, ∀ t : ℝ, 0 < t → t < delta →
                 ‖P.iSigma p + t • nuInward p‖ < 1
) := by
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
      hEarlier,oN,quarterTurn,R,Ru,hActions,hDelta,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,
      epsilonTube,hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,
      hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,
      E,hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,
      sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,
      unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,
      Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,
      hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,
      Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi⟩ :=
    Task0304ActualPacketPolarCircleGerm.ball_safe_packet_actual_polar_circle_germ
      e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  obtain ⟨hCompact,hEmbedding,hBound⟩ := actual_packet_compact_embedding_bound m hm h2 w P
  letI : CompactSpace P.Sigma := hCompact
  letI : T2Space P.Sigma := hEmbedding.t2Space
  have hKBound : ∀ x ∈ P.K, ‖x‖ ≤ 1 := by
    intro x hx
    exact hBound (ULift.up (⟨x,hx⟩ : ↥P.K))
  have hNew := actual_exterior_lift_inward_page P.Sigma P.iSigma hiSmooth hiImm hBound
    P.K hKBound epsilonTube hEpsilonTube sInfinity
    (fun p => quarterTurn p (sInfinity p)) hsInfinity hTauSmooth
    hNormalInfinity hTauNormal psi hPsi phi hPhi Ejoint hJointFormula Gpolar hNear
  exact ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
    hEarlier,oN,quarterTurn,R,Ru,hActions,hDelta,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,
    epsilonTube,hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,
    hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,
    E,hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,
    sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,
    unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,
    Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,
    hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,
    Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hNew⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualPacketInwardNormalPage
