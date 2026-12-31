import KnotHolonomy.Unknotting.DiagramEquivalence.EmbeddingStability
import KnotHolonomy.Unknotting.DiagramEquivalence.Diagram
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Actual local stability and tracking of regular planar diagrams

A jointly smooth finite-parameter family agreeing with one actual base Diagram
has a common open parameter neighborhood with smoothly moving finite crossing
preimages. The old ordered crossing labels and the fixed swapDouble involution
classify every actual nearby collision exactly. Regularity, finiteness,
transversality and the absence of triple points are derived.

Each local branch is constructed by an actual inverse-function chart for the
augmented pair equation. Circle exponential covering charts transfer its unique
zero graph back to actual circle points. Compactness of Circle and Circle² makes
the local geometry uniform. This module establishes geometry and transported
crossing choices; ambient graph isotopy and diagram free equivalence are later
results.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace KnotHolonomy.Unknotting.DiagramEquivalence.DiagramStability

section NormedImplicit
variable {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ A] in
private theorem fderiv_slice {g : P × A → A} (hg : ContDiff ℝ ∞ g) (p : P) (u : A) :
    fderiv ℝ (fun v => g (p, v)) u =
      (fderiv ℝ g (p, u)).comp (ContinuousLinearMap.inr ℝ P A) :=
  ((hg.differentiable (by simp) (p, u)).hasFDerivAt.comp u
    ((hasFDerivAt_const p u).prodMk (hasFDerivAt_id u))).fderiv

/-- A genuine smooth local zero graph with an open source neighborhood and
unique zeros there, constructed from the actual inverse-function chart. -/
theorem exists_smooth_zero_graph
    {g : P × A → A} {p₀ : P} {u₀ : A} (hg : ContDiff ℝ ∞ g)
    (hzero : g (p₀, u₀) = 0)
    (hreg : Injective (fderiv ℝ (fun u => g (p₀, u)) u₀)) :
    ∃ (U : Set P) (V : Set (P × A)) (ψ : P → A),
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen V ∧ (p₀, u₀) ∈ V ∧
      ContDiffOn ℝ ∞ ψ U ∧ ψ p₀ = u₀ ∧
      (∀ p ∈ U, g (p, ψ p) = 0 ∧ (p, ψ p) ∈ V ∧
        Injective (fderiv ℝ (fun u => g (p, u)) (ψ p))) ∧
      (∀ p u, (p, u) ∈ V → g (p, u) = 0 → u = ψ p) := by
  let D : P × A → (A →L[ℝ] A) := fun z =>
    (fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ P A)
  have hD : Continuous D := (hg.continuous_fderiv (by simp)).clm_comp_const _
  have hD₀ : Injective (D (p₀, u₀)) := by
    simpa only [D, ← fderiv_slice hg] using hreg
  let G : P × A → P × A := fun z => (z.1, g z)
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk hg
  have hGd : fderiv ℝ G (p₀, u₀) =
      (ContinuousLinearMap.fst ℝ P A).prod (fderiv ℝ g (p₀, u₀)) :=
    (hasFDerivAt_fst.prodMk (hg.differentiable (by simp) (p₀, u₀)).hasFDerivAt).fderiv
  have hGi : Injective (fderiv ℝ G (p₀, u₀)) := by
    rw [hGd]
    rintro ⟨p, u⟩ ⟨q, v⟩ heq
    have hpq : p = q := congrArg Prod.fst heq
    subst q
    have heq' := congrArg Prod.snd heq
    change fderiv ℝ g (p₀, u₀) (p, u) = fderiv ℝ g (p₀, u₀) (p, v) at heq'
    have heq'' : fderiv ℝ g (p₀, u₀) (p, 0) + D (p₀, u₀) u =
        fderiv ℝ g (p₀, u₀) (p, 0) + D (p₀, u₀) v := by
      simpa only [D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ← map_add, Prod.mk_add_mk, add_zero, zero_add] using heq'
    have huv := hD₀ (add_left_cancel heq'')
    rw [huv]
  let L : (P × A) ≃L[ℝ] (P × A) :=
    (LinearEquiv.ofBijective (fderiv ℝ G (p₀, u₀)).toLinearMap
      ⟨hGi, (LinearMap.injective_iff_surjective).mp hGi⟩).toContinuousLinearEquiv
  have hL : HasFDerivAt G (L : (P × A) →L[ℝ] (P × A)) (p₀, u₀) :=
    (hG.differentiable (by simp) (p₀, u₀)).hasFDerivAt
  obtain ⟨e, he, hem, hes, het⟩ := exists_smooth_inverse_chart hG L hL
  let R : Set (P × A) := {z | Injective (D z)}
  have hRo : IsOpen R := ContinuousLinearMap.isOpen_injective.preimage hD
  let V : Set (P × A) := e.source ∩ R
  let ψ : P → A := fun p => (e.symm (p, 0)).2
  have hbase : e.symm (p₀, 0) = (p₀, u₀) := by
    have hh := e.left_inv hem
    simpa only [he, G, hzero] using hh
  let U₀ : Set P := (fun p => (p, (0 : A))) ⁻¹' e.target
  have hU₀ : IsOpen U₀ := e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hψ : ContDiffOn ℝ ∞ (fun p : P => e.symm (p, 0)) U₀ :=
    het.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ h => h)
  let U : Set P := U₀ ∩ (fun p => e.symm (p, 0)) ⁻¹' R
  have hU : IsOpen U := hψ.continuousOn.isOpen_inter_preimage hU₀ hRo
  have hp₀ : p₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · have hh := e.map_source hem
      simpa only [U₀, Set.mem_preimage, he, G, hzero] using hh
    · change Injective (D (e.symm (p₀, 0)))
      rw [hbase]
      exact hD₀
  have hfst (p : P) (hp : p ∈ U₀) : (e.symm (p, 0)).1 = p := by
    have hh := congrArg Prod.fst (e.right_inv hp)
    simpa only [he, G] using hh
  refine ⟨U, V, ψ, hU, hp₀, e.open_source.inter hRo, ⟨hem, hD₀⟩,
    hψ.snd.mono inter_subset_left, congrArg Prod.snd hbase, ?_, ?_⟩
  · intro p hp
    have hpgraph : e.symm (p, 0) = (p, ψ p) := Prod.ext (hfst p hp.1) rfl
    have hmap := e.right_inv hp.1
    have hz : g (p, ψ p) = 0 := by
      have hh := congrArg Prod.snd hmap
      simpa only [he, G, hpgraph] using hh
    refine ⟨hz, ⟨?_, ?_⟩, ?_⟩
    · simpa only [hpgraph] using e.map_target hp.1
    · simpa only [Set.mem_preimage, R, D, hpgraph] using hp.2
    · rw [fderiv_slice hg]
      have hpR : Injective (D (e.symm (p, 0))) := hp.2
      rw [hpgraph] at hpR
      exact hpR
  · intro p u hu hgu
    have hh := congrArg Prod.snd (e.left_inv hu.1)
    simpa only [he, G, hgu] using hh.symm

end NormedImplicit

/-- The actual linearized planar pair equation. -/
def pairLinear (v w : Plane) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.proj 0).smulRight v - (ContinuousLinearMap.proj 1).smulRight w

@[simp] theorem pairLinear_apply (v w u : Plane) : pairLinear v w u = u 0 • v - u 1 • w := rfl

theorem pairLinear_injective_iff (v w : Plane) :
    Injective (pairLinear v w) ↔ LinearIndependent ℝ ![v, w] := by
  constructor
  · intro hi
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hh : pairLinear v w ![g 0, -g 1] = pairLinear v w 0 := by
      simpa [Fin.sum_univ_succ, pairLinear_apply, sub_eq_add_neg] using hg
    have hzero := hi hh
    have h0 := congrFun hzero 0
    have h1 := congrFun hzero 1
    fin_cases i
    · simpa using h0
    · simpa using h1
  · intro h
    rw [Fintype.linearIndependent_iff] at h
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    have hh : ∑ i : Fin 2, (![u 0, -u 1] : Fin 2 → ℝ) i • (![v, w] : Fin 2 → Plane) i = 0 := by
      simpa [Fin.sum_univ_succ, pairLinear_apply, sub_eq_add_neg] using hu
    have h0 := h _ hh 0
    have h1 := h _ hh 1
    funext i
    fin_cases i
    · simpa using h0
    · simpa using h1

/-- The actual angular curve through a circle point has the stated derivative. -/
theorem angular_hasDerivAt {f : Circle → Plane}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ f) (a : Circle) :
    HasDerivAt (fun s : ℝ => f (a * Circle.exp s)) (angularTangent f a) 0 :=
  (((hf.comp (contMDiff_const.mul contMDiff_circleExp)).contDiff).differentiable (by simp) 0).hasDerivAt

/-- Moving the angle origin gives the actual angular tangent at the moved point. -/
theorem shifted_angular_hasDerivAt {f : Circle → Plane}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ f) (a : Circle) (u : ℝ) :
    HasDerivAt (fun s : ℝ => f (a * Circle.exp s)) (angularTangent f (a * Circle.exp u)) u := by
  have h := (angular_hasDerivAt hf (a * Circle.exp u)).scomp_of_eq u
    ((hasDerivAt_id u).sub_const u) (by simp)
  convert! h using 1
  · funext s
    dsimp only [Function.comp_def, id_eq]
    congr 1
    rw [mul_assoc, ← Circle.exp_add]
    congr 2
    ring
  · simp

/-- Pair equations use the actual two angular source curves. -/
def pairEquation {P : Type*} (F : P × Circle → Plane) (a b : Circle)
    (z : P × Plane) : Plane := F (z.1, a * Circle.exp (z.2 0)) - F (z.1, b * Circle.exp (z.2 1))

section Pairs
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] in
/-- The concrete pair equation is jointly smooth in parameters and both angles. -/
theorem pairEquation_contDiff {F : P × Circle → Plane}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F) (a b : Circle) :
    ContDiff ℝ ∞ (pairEquation F a b) := by
  have hp : ContMDiff 𝓘(ℝ, P × Plane) 𝓘(ℝ, P) ∞ (fun z : P × Plane => z.1) :=
    contDiff_fst.contMDiff
  have hu (i : Fin 2) : ContMDiff 𝓘(ℝ, P × Plane) 𝓘(ℝ, ℝ) ∞
      (fun z : P × Plane => z.2 i) :=
    ((ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).contDiff.comp contDiff_snd).contMDiff
  exact (hF.comp (hp.prodMk (contMDiff_const.mul (contMDiff_circleExp.comp (hu 0))))).contDiff.sub
    (hF.comp (hp.prodMk (contMDiff_const.mul (contMDiff_circleExp.comp (hu 1))))).contDiff

omit [FiniteDimensional ℝ P] in
/-- The partial derivative of the actual pair equation is the actual pair of
angular tangents, including its required second-branch minus sign. -/
theorem pairEquation_fderiv {F : P × Circle → Plane}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (a b : Circle) (p : P) (u : Plane) :
    fderiv ℝ (fun v => pairEquation F a b (p, v)) u =
      pairLinear (angularTangent (fun x => F (p, x)) (a * Circle.exp (u 0)))
        (angularTangent (fun x => F (p, x)) (b * Circle.exp (u 1))) := by
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ (fun x => F (p, x)) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have ha := (shifted_angular_hasDerivAt hs a (u 0)).hasFDerivAt.comp u
    (ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt
  have hb := (shifted_angular_hasDerivAt hs b (u 1)).hasFDerivAt.comp u
    (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt
  have hd : HasFDerivAt (fun v => pairEquation F a b (p, v))
      (pairLinear (angularTangent (fun x => F (p, x)) (a * Circle.exp (u 0)))
        (angularTangent (fun x => F (p, x)) (b * Circle.exp (u 1)))) u := by
    convert! ha.sub hb using 1
  exact hd.fderiv

/-- An actual product angular chart around any pair of circle points. -/
theorem exists_pair_angle_chart (a b : Circle) :
    ∃ e : OpenPartialHomeomorph Plane (Circle × Circle),
      (0 : Plane) ∈ e.source ∧ ∀ u, e u = (a * Circle.exp (u 0), b * Circle.exp (u 1)) := by
  have ha : IsLocalHomeomorph (fun t : ℝ => a * Circle.exp t) :=
    (Homeomorph.mulLeft a).isLocalHomeomorph.comp isLocalHomeomorph_circleExp
  have hb : IsLocalHomeomorph (fun t : ℝ => b * Circle.exp t) :=
    (Homeomorph.mulLeft b).isLocalHomeomorph.comp isLocalHomeomorph_circleExp
  obtain ⟨ea, hea, hfa⟩ := ha 0
  obtain ⟨eb, heb, hfb⟩ := hb 0
  let q : Plane ≃L[ℝ] (ℝ × ℝ) := (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv
  let e := q.toHomeomorph.toOpenPartialHomeomorph.trans (ea.prod eb)
  refine ⟨e, ?_, ?_⟩
  · exact ⟨mem_univ _, hea, heb⟩
  · intro u
    change (ea (u 0), eb (u 1)) = _
    rw [← hfa, ← hfb]

/-- Locally moving genuine crossing preimages, with actual pair classification. -/
structure LocalPairTracking (D : Diagram) (F : P × Circle → Plane) (p₀ : P)
    (c : OrderedDouble D.curve) where
  domain : Set P
  open_domain : IsOpen domain
  base_mem : p₀ ∈ domain
  first : P → Circle
  second : P → Circle
  first_smooth : ContMDiffOn 𝓘(ℝ, P) (𝓡 1) ∞ first domain
  second_smooth : ContMDiffOn 𝓘(ℝ, P) (𝓡 1) ∞ second domain
  first_base : first p₀ = c.val.1
  second_base : second p₀ = c.val.2
  is_double : ∀ p ∈ domain, first p ≠ second p ∧ F (p, first p) = F (p, second p)
  transverse : ∀ p ∈ domain, LinearIndependent ℝ
    ![angularTangent (fun x => F (p, x)) (first p), angularTangent (fun x => F (p, x)) (second p)]
  local_complete : ∀ᶠ q : P × (Circle × Circle) in 𝓝 (p₀, c.val),
    F (q.1, q.2.1) = F (q.1, q.2.2) → q.2 = (first q.1, second q.1)

/-- Every actual transverse base double pair has smoothly moving actual
preimages and an exact local classification of all nearby collisions. -/
theorem exists_localPairTracking (D : Diagram) {F : P × Circle → Plane} {p₀ : P}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hbase : ∀ x, F (p₀, x) = D.curve x) (c : OrderedDouble D.curve) :
    Nonempty (LocalPairTracking D F p₀ c) := by
  let a := c.val.1
  let b := c.val.2
  have hFbase : (fun x => F (p₀, x)) = D.curve := funext hbase
  have hz : pairEquation F a b (p₀, (0 : Plane)) = 0 := by
    simpa [pairEquation, a, b, hbase] using sub_eq_zero.mpr c.property.2
  have hr : Injective (fderiv ℝ (fun u => pairEquation F a b (p₀, u)) 0) := by
    rw [pairEquation_fderiv hF]
    simp only [Pi.zero_apply, Circle.exp_zero, mul_one, hFbase]
    exact (pairLinear_injective_iff _ _).mpr (D.transverse c)
  obtain ⟨U, V, ψ, hU, hp₀, hV, hv₀, hψ, hψ₀, hsol, huniq⟩ :=
    exists_smooth_zero_graph (pairEquation_contDiff hF a b) hz hr
  let first : P → Circle := fun p => a * Circle.exp (ψ p 0)
  let second : P → Circle := fun p => b * Circle.exp (ψ p 1)
  have hcoord (i : Fin 2) : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, ℝ) ∞ (fun p => ψ p i) U :=
    ((ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).contDiff.comp_contDiffOn hψ).contMDiffOn
  have hfirst : ContMDiffOn 𝓘(ℝ, P) (𝓡 1) ∞ first U :=
    contMDiff_const.contMDiffOn.mul (contMDiff_circleExp.comp_contMDiffOn (hcoord 0))
  have hsecond : ContMDiffOn 𝓘(ℝ, P) (𝓡 1) ∞ second U :=
    contMDiff_const.contMDiffOn.mul (contMDiff_circleExp.comp_contMDiffOn (hcoord 1))
  have hf₀ : first p₀ = a := by simp [first, hψ₀]
  have hs₀ : second p₀ = b := by simp [second, hψ₀]
  have hfc := hfirst.continuousOn.continuousAt (hU.mem_nhds hp₀)
  have hsc := hsecond.continuousOn.continuousAt (hU.mem_nhds hp₀)
  have hne : first p₀ ≠ second p₀ := by simpa only [hf₀, hs₀] using c.property.1
  have hnear : ∀ᶠ p in 𝓝 p₀, p ∈ U ∧ first p ≠ second p := by
    filter_upwards [hU.mem_nhds hp₀,
      (hfc.prodMk hsc).preimage_mem_nhds
        ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hne)] with p hp hn
    exact ⟨hp, hn⟩
  obtain ⟨W, hWsub, hW, hpW⟩ := mem_nhds_iff.mp hnear
  have hcomplete : ∀ᶠ q : P × (Circle × Circle) in 𝓝 (p₀, c.val),
      F (q.1, q.2.1) = F (q.1, q.2.2) → q.2 = (first q.1, second q.1) := by
    obtain ⟨e, he₀, he⟩ := exists_pair_angle_chart a b
    have heval : e 0 = c.val := by simpa [a, b] using he 0
    have hct : c.val ∈ e.target := heval ▸ e.map_source he₀
    have hinv : e.symm c.val = 0 := by simpa only [heval] using e.left_inv he₀
    have hc : ContinuousAt (fun q : P × (Circle × Circle) => (q.1, e.symm q.2)) (p₀, c.val) :=
      continuous_fst.continuousAt.prodMk ((e.symm.continuousAt hct).comp (x := (p₀, c.val)) continuous_snd.continuousAt)
    have hvnear : ∀ᶠ q : P × (Circle × Circle) in 𝓝 (p₀, c.val), (q.1, e.symm q.2) ∈ V :=
      hc.preimage_mem_nhds (by simpa only [hinv] using hV.mem_nhds hv₀)
    filter_upwards [hvnear,
      continuous_snd.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hct)] with q hqV hqt
    intro hqeq
    have hea : a * Circle.exp (e.symm q.2 0) = q.2.1 := by
      simpa only [he] using congrArg Prod.fst (e.right_inv hqt)
    have heb : b * Circle.exp (e.symm q.2 1) = q.2.2 := by
      simpa only [he] using congrArg Prod.snd (e.right_inv hqt)
    have hgzero : pairEquation F a b (q.1, e.symm q.2) = 0 := by
      simpa only [pairEquation, hea, heb] using sub_eq_zero.mpr hqeq
    have hqψ := huniq q.1 (e.symm q.2) hqV hgzero
    calc
      q.2 = e (e.symm q.2) := (e.right_inv hqt).symm
      _ = e (ψ q.1) := congrArg e hqψ
      _ = (first q.1, second q.1) := he (ψ q.1)
  refine ⟨{ domain := W
            open_domain := hW
            base_mem := hpW
            first := first
            second := second
            first_smooth := hfirst.mono (fun p hp => (hWsub hp).1)
            second_smooth := hsecond.mono (fun p hp => (hWsub hp).1)
            first_base := hf₀
            second_base := hs₀
            is_double := ?_
            transverse := ?_
            local_complete := hcomplete }⟩
  · intro p hp
    exact ⟨(hWsub hp).2, sub_eq_zero.mp (hsol p (hWsub hp).1).1⟩
  · intro p hp
    have hi := (hsol p (hWsub hp).1).2.2
    rw [pairEquation_fderiv hF] at hi
    exact (pairLinear_injective_iff _ _).mp hi

/-- A common open neighborhood with an explicitly tracked finite set of
crossing preimages and the original fixed partner involution `swapDouble`. -/
structure Tracking (D : Diagram) (F : P × Circle → Plane) (p₀ : P) where
  domain : Set P
  open_domain : IsOpen domain
  base_mem : p₀ ∈ domain
  node : OrderedDouble D.curve → P → Circle
  node_smooth : ∀ c, ContMDiffOn 𝓘(ℝ, P) (𝓡 1) ∞ (node c) domain
  node_base : ∀ c, node c p₀ = c.val.1
  node_injective : ∀ p ∈ domain, Injective (fun c => node c p)
  exact_pairs : ∀ p ∈ domain, ∀ x y,
    (x ≠ y ∧ F (p, x) = F (p, y)) ↔
      ∃ c : OrderedDouble D.curve, x = node c p ∧ y = node (swapDouble c) p
  regular : ∀ p ∈ domain, ∀ x,
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (p, y)) x
  finite_double : ∀ p ∈ domain, (orderedDouble (fun x => F (p, x))).Finite
  noTriple : ∀ p ∈ domain, ∀ x y z, F (p, x) = F (p, y) → F (p, x) = F (p, z) →
    x = y ∨ x = z ∨ y = z
  transverse : ∀ p ∈ domain, ∀ c : OrderedDouble (fun x => F (p, x)),
    LinearIndependent ℝ ![angularTangent (fun x => F (p, x)) c.val.1,
      angularTangent (fun x => F (p, x)) c.val.2]

/-- Actual local stability of a regular plane diagram. All moving nodes,
all-pair classification, fixed mates, finiteness, no-triple, regularity and
transversality are constructed from joint smoothness and the base diagram. -/
theorem exists_tracking (D : Diagram) {F : P × Circle → Plane} {p₀ : P}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hbase : ∀ x, F (p₀, x) = D.curve x) : Nonempty (Tracking D F p₀) := by
  classical
  let : Fintype (OrderedDouble D.curve) := D.finite_double.fintype
  let T : (c : OrderedDouble D.curve) → LocalPairTracking D F p₀ c :=
    fun c => Classical.choice (exists_localPairTracking D hF hbase c)
  have hfirst (c : OrderedDouble D.curve) : ContinuousAt (T c).first p₀ :=
    (T c).first_smooth.continuousOn.continuousAt ((T c).open_domain.mem_nhds (T c).base_mem)
  have hsecond (c : OrderedDouble D.curve) : ContinuousAt (T c).second p₀ :=
    (T c).second_smooth.continuousOn.continuousAt ((T c).open_domain.mem_nhds (T c).base_mem)
  have hdomains : ∀ᶠ p in 𝓝 p₀, ∀ c, p ∈ (T c).domain :=
    Filter.eventually_all.mpr fun c => (T c).open_domain.mem_nhds (T c).base_mem
  have hswapOne (c : OrderedDouble D.curve) :
      ∀ᶠ p in 𝓝 p₀, (T c).second p = (T (swapDouble c)).first p := by
    let q : P → P × (Circle × Circle) := fun p => (p, (T c).second p, (T c).first p)
    have hq : ContinuousAt q p₀ := continuous_id.continuousAt.prodMk ((hsecond c).prodMk (hfirst c))
    have hb : q p₀ = (p₀, (swapDouble c).val) := by
      change (p₀, (T c).second p₀, (T c).first p₀) = _
      rw [(T c).first_base, (T c).second_base]
      rfl
    have ht : Tendsto q (𝓝 p₀) (𝓝 (p₀, (swapDouble c).val)) := by
      simpa only [hb] using hq.tendsto
    filter_upwards [ht.eventually (T (swapDouble c)).local_complete, hdomains] with p hp hdom
    exact congrArg Prod.fst (hp ((T c).is_double p (hdom c)).2.symm)
  have hswaps : ∀ᶠ p in 𝓝 p₀, ∀ c, (T c).second p = (T (swapDouble c)).first p :=
    Filter.eventually_all.mpr hswapOne
  have hne (c d : OrderedDouble D.curve) (hcd : c ≠ d) :
      ∀ᶠ p in 𝓝 p₀, (T c).first p ≠ (T d).first p := by
    have hb : (T c).first p₀ ≠ (T d).first p₀ := by
      rw [(T c).first_base, (T d).first_base]
      exact fun h => hcd (D.orderedDouble_fst_injective h)
    exact ((hfirst c).prodMk (hfirst d)).preimage_mem_nhds
      ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hb)
  have hnodes : ∀ᶠ p in 𝓝 p₀, Injective (fun c => (T c).first p) := by
    have hall : ∀ᶠ p in 𝓝 p₀, ∀ c d : OrderedDouble D.curve,
        c ≠ d → (T c).first p ≠ (T d).first p := by
      apply Filter.eventually_all.mpr
      intro c
      apply Filter.eventually_all.mpr
      intro d
      by_cases hcd : c = d
      · exact Filter.Eventually.of_forall fun _ hn => False.elim (hn hcd)
      · exact (hne c d hcd).mono fun _ h _ => h
    filter_upwards [hall] with p hp
    intro c d hcd
    by_contra hne'
    exact hp c d hne' hcd
  have hFbase : (fun x => F (p₀, x)) = D.curve := funext hbase
  have hlocal (x : Circle) := circle_parameterized_local_embedding hF
    (show IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (p₀, y)) x by
      simpa only [hFbase] using D.regular x)
  have hreg : ∀ᶠ p in 𝓝 p₀, ∀ x,
      IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (p, y)) x := by
    have he := isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun p x => IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (p, y)) x)
      (fun x (_ : x ∈ (univ : Set Circle)) => by
        obtain ⟨U, hU, _, hr⟩ := hlocal x
        exact Filter.eventually_of_mem hU hr)
    filter_upwards [he] with p hp
    exact fun x => hp x (mem_univ _)
  have hpoint : ∀ z : Circle × Circle,
      ∀ᶠ q : P × (Circle × Circle) in 𝓝 (p₀, z),
        (q.2.1 ≠ q.2.2 ∧ F (q.1, q.2.1) = F (q.1, q.2.2)) →
          ∃ c : OrderedDouble D.curve, q.2 = ((T c).first q.1, (T c).second q.1) := by
    rintro ⟨x, y⟩
    by_cases hxy : x = y
    · subst y
      obtain ⟨U, hU, hi, _⟩ := hlocal x
      have h₁ : Continuous (fun q : P × (Circle × Circle) => (q.1, q.2.1)) := by fun_prop
      have h₂ : Continuous (fun q : P × (Circle × Circle) => (q.1, q.2.2)) := by fun_prop
      filter_upwards [h₁.continuousAt.preimage_mem_nhds hU,
        h₂.continuousAt.preimage_mem_nhds hU] with q hq₁ hq₂
      intro hq
      exact False.elim (hq.1 (hi q.1 q.2.1 q.2.2 hq₁ hq₂ hq.2))
    · by_cases heq : D.curve x = D.curve y
      · let c : OrderedDouble D.curve := ⟨(x, y), hxy, heq⟩
        filter_upwards [(T c).local_complete] with q hq
        exact fun h => ⟨c, hq h.2⟩
      · have hne₀ : F (p₀, x) ≠ F (p₀, y) := by simpa only [hbase] using heq
        have h₁ : Continuous (fun q : P × (Circle × Circle) => F (q.1, q.2.1)) :=
          hF.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
        have h₂ : Continuous (fun q : P × (Circle × Circle) => F (q.1, q.2.2)) :=
          hF.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
        filter_upwards [(isClosed_eq h₁ h₂).isOpen_compl.mem_nhds hne₀] with q hq
        exact fun h => False.elim (hq h.2)
  have hcover : ∀ᶠ p in 𝓝 p₀, ∀ z : Circle × Circle,
      (z.1 ≠ z.2 ∧ F (p, z.1) = F (p, z.2)) →
        ∃ c : OrderedDouble D.curve, z = ((T c).first p, (T c).second p) := by
    have he := isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun p z => (z.1 ≠ z.2 ∧ F (p, z.1) = F (p, z.2)) →
        ∃ c : OrderedDouble D.curve, z = ((T c).first p, (T c).second p))
      (fun z (_ : z ∈ (univ : Set (Circle × Circle))) => hpoint z)
    filter_upwards [he] with p hp
    exact fun z => hp z (mem_univ _)
  have hall : ∀ᶠ p in 𝓝 p₀,
      (∀ c, p ∈ (T c).domain) ∧
      (∀ c, (T c).second p = (T (swapDouble c)).first p) ∧
      Injective (fun c => (T c).first p) ∧
      (∀ x, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (p, y)) x) ∧
      (∀ z : Circle × Circle, (z.1 ≠ z.2 ∧ F (p, z.1) = F (p, z.2)) →
        ∃ c : OrderedDouble D.curve, z = ((T c).first p, (T c).second p)) := by
    filter_upwards [hdomains, hswaps, hnodes, hreg, hcover] with p h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  obtain ⟨U, hUsub, hU, hp₀⟩ := mem_nhds_iff.mp hall
  have hclass (p : P) (hp : p ∈ U) (x y : Circle) :
      (x ≠ y ∧ F (p, x) = F (p, y)) ↔
        ∃ c : OrderedDouble D.curve, x = (T c).first p ∧ y = (T (swapDouble c)).first p := by
    constructor
    · intro hxy
      obtain ⟨c, hc⟩ := (hUsub hp).2.2.2.2 (x, y) hxy
      refine ⟨c, congrArg Prod.fst hc, ?_⟩
      exact (congrArg Prod.snd hc).trans ((hUsub hp).2.1 c)
    · rintro ⟨c, rfl, rfl⟩
      simpa only [← (hUsub hp).2.1 c] using (T c).is_double p ((hUsub hp).1 c)
  refine ⟨{ domain := U
            open_domain := hU
            base_mem := hp₀
            node := fun c => (T c).first
            node_smooth := fun c => (T c).first_smooth.mono (fun p hp => (hUsub hp).1 c)
            node_base := fun c => (T c).first_base
            node_injective := fun p hp => (hUsub hp).2.2.1
            exact_pairs := hclass
            regular := fun p hp => (hUsub hp).2.2.2.1
            finite_double := ?_
            noTriple := ?_
            transverse := ?_ }⟩
  · intro p hp
    apply (Set.finite_range (fun c : OrderedDouble D.curve =>
      ((T c).first p, (T (swapDouble c)).first p))).subset
    intro z hz
    obtain ⟨c, hx, hy⟩ := (hclass p hp z.1 z.2).mp hz
    exact ⟨c, (Prod.ext hx hy).symm⟩
  · intro p hp x y z hxy hxz
    by_cases h₁ : x = y
    · exact Or.inl h₁
    by_cases h₂ : x = z
    · exact Or.inr (Or.inl h₂)
    obtain ⟨c, hc, hy⟩ := (hclass p hp x y).mp ⟨h₁, hxy⟩
    obtain ⟨d, hd, hz⟩ := (hclass p hp x z).mp ⟨h₂, hxz⟩
    have hcd : c = d := (hUsub hp).2.2.1 (hc.symm.trans hd)
    subst d
    exact Or.inr (Or.inr (hy.trans hz.symm))
  · intro p hp z
    obtain ⟨c, hx, hy⟩ := (hclass p hp z.val.1 z.val.2).mp z.property
    rw [hx, hy, ← (hUsub hp).2.1 c]
    exact (T c).transverse p ((hUsub hp).1 c)

namespace Tracking
omit [FiniteDimensional ℝ P]
variable {D : Diagram} {F : P × Circle → Plane} {p₀ : P}

/-- The explicitly tracked actual ordered pair bearing one fixed base label. -/
def pairAt (h : Tracking D F p₀) (p : P) (hp : p ∈ h.domain) (c : OrderedDouble D.curve) :
    OrderedDouble (fun x => F (p, x)) :=
  ⟨(h.node c p, h.node (swapDouble c) p), (h.exact_pairs p hp _ _).mpr ⟨c, rfl, rfl⟩⟩

/-- The finite base labels classify the actual new ordered double pairs bijectively. -/
def orderedDoubleEquiv (h : Tracking D F p₀) (p : P) (hp : p ∈ h.domain) :
    OrderedDouble D.curve ≃ OrderedDouble (fun x => F (p, x)) :=
  Equiv.ofBijective (h.pairAt p hp) ⟨by
    intro c d hcd
    exact h.node_injective p hp (congrArg (fun z => z.val.1) hcd), by
    intro z
    obtain ⟨c, hx, hy⟩ := (h.exact_pairs p hp z.val.1 z.val.2).mp z.property
    exact ⟨c, Subtype.ext (Prod.ext hx.symm hy.symm)⟩⟩

@[simp] theorem orderedDoubleEquiv_apply (h : Tracking D F p₀) (p : P) (hp : p ∈ h.domain)
    (c : OrderedDouble D.curve) : h.orderedDoubleEquiv p hp c = h.pairAt p hp c := rfl

@[simp] theorem orderedDoubleEquiv_swap (h : Tracking D F p₀) (p : P) (hp : p ∈ h.domain)
    (c : OrderedDouble D.curve) :
    h.orderedDoubleEquiv p hp (swapDouble c) = swapDouble (h.orderedDoubleEquiv p hp c) := by
  apply Subtype.ext
  change (h.node (swapDouble c) p, h.node (swapDouble (swapDouble c)) p) =
    (h.node (swapDouble c) p, h.node c p)
  rw [swapDouble_swapDouble]

@[simp] theorem orderedDoubleEquiv_symm_swap (h : Tracking D F p₀) (p : P) (hp : p ∈ h.domain)
    (c : OrderedDouble (fun x => F (p, x))) :
    (h.orderedDoubleEquiv p hp).symm (swapDouble c) =
      swapDouble ((h.orderedDoubleEquiv p hp).symm c) := by
  apply (h.orderedDoubleEquiv p hp).injective
  rw [Equiv.apply_symm_apply, orderedDoubleEquiv_swap, Equiv.apply_symm_apply]

/-- An actual nearby Diagram, with the original over/under choices transported
through the constructed fixed-label bijection. -/
def diagramAt (h : Tracking D F p₀)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (p : P) (hp : p ∈ h.domain) : Diagram where
  curve := fun x => F (p, x)
  smooth := hF.comp (contMDiff_const.prodMk contMDiff_id)
  regular := h.regular p hp
  finite_double := h.finite_double p hp
  noTriple := h.noTriple p hp
  transverse := h.transverse p hp
  «over» c := D.over ((h.orderedDoubleEquiv p hp).symm c)
  over_swap c := by rw [orderedDoubleEquiv_symm_swap, D.over_swap]

@[simp] theorem diagramAt_curve (h : Tracking D F p₀)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (p : P) (hp : p ∈ h.domain) (x : Circle) : (h.diagramAt hF p hp).curve x = F (p, x) := rfl

@[simp] theorem diagramAt_over (h : Tracking D F p₀)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (p : P) (hp : p ∈ h.domain) (c : OrderedDouble D.curve) :
    (h.diagramAt hF p hp).over (h.orderedDoubleEquiv p hp c) = D.over c := by
  change D.over ((h.orderedDoubleEquiv p hp).symm (h.orderedDoubleEquiv p hp c)) = _
  rw [Equiv.symm_apply_apply]

end Tracking

end Pairs

end KnotHolonomy.Unknotting.DiagramEquivalence.DiagramStability






