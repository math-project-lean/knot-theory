import Mathlib.Tactic.FinCases
import KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframeRegularity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ENNReal ContDiff Manifold BigOperators InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
open OriginalEndScalarOneFormGraphHasItsActualLinearCore
  (the_original_end_scalar_one_form_graph_has_its_actual_linear_core)
open private frameJet_add frameJet_smul rankOne_frame_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteTimeEndCoreSumsRecoverTheirActualSmoothSpatialForms

private abbrev Tangents (K : Representative) := TangentBundle (𝓡 3) (Complement K)

private theorem positive_order (ν : ℕ) (hn : (ν : ℝ) ≠ 0) : 0 < ν := by
  apply Nat.pos_of_ne_zero
  intro h
  exact hn (by rw [h, Nat.cast_zero])

private theorem smooth_eval (K : Representative) (ν : ℕ) (hn : (ν : ℝ) ≠ 0)
    (a : Core K ν hn) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : Tangents K => a.val z.proj z.2) := by
  have hp : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
      (fun z : Tangents K => z.proj) := contMDiff_proj _
  have hrow (j : Fin 3) :
      ContMDiff (𝓡 3).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : Tangents K =>
          patchedConeCoframe K (ν : ℝ) 1 z.proj j z.2 *
          a.val z.proj (patchedConeFrame K (ν : ℝ) 1 z.proj j)) :=
    (patchedConeCoframe_contMDiff K hn 1 j).mul
      ((rankOne_frame_smooth K ν hn a.val a.property.1 j).comp hp)
  have he :
      (fun z : Tangents K => a.val z.proj z.2) =
      fun z : Tangents K => ∑ j : Fin 3,
        patchedConeCoframe K (ν : ℝ) 1 z.proj j z.2 *
          a.val z.proj (patchedConeFrame K (ν : ℝ) 1 z.proj j) := by
    funext z
    have h := congrArg (a.val z.proj)
      (patchedConeFrame_expansion K hn 1 z.proj z.2)
    simpa only [map_sum, map_smul, smul_eq_mul] using h.symm
  rw [he]
  exact ContMDiff.sum fun j _ => hrow j

private theorem evaluate_sum (K : Representative) (ν : ℕ) (hn : (ν : ℝ) ≠ 0)
    (m : ℕ) (b : Fin m → Core K ν hn) (w : Fin m → ℝ → ℝ)
    (t : ℝ) (q : Complement K) (v : TangentSpace (𝓡 3) q) :
    (∑ i, w i t • (b i).val q) v = ∑ i, w i t * (b i).val q v := by
  rw [_root_.sum_apply]
  simp only [_root_.smul_apply, smul_eq_mul]

private theorem smooth_sum (K : Representative) (ν : ℕ) (hn : (ν : ℝ) ≠ 0)
    (m : ℕ) (b : Fin m → Core K ν hn) (w : Fin m → ℝ → ℝ)
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 3).tangent) 𝓘(ℝ,ℝ) ∞
      (fun z : ℝ × Tangents K => (∑ i, w i z.1 • (b i).val z.2.proj) z.2.2) := by
  have he :
      (fun z : ℝ × Tangents K => (∑ i, w i z.1 • (b i).val z.2.proj) z.2.2) =
      fun z : ℝ × Tangents K => ∑ i, w i z.1 * (b i).val z.2.proj z.2.2 :=
    funext fun z => evaluate_sum K ν hn m b w z.1 z.2.proj z.2.2
  rw [he]
  apply ContMDiff.sum
  intro i _
  exact ((hw i).comp_contMDiff contMDiff_fst).mul
    ((smooth_eval K ν hn (b i)).comp contMDiff_snd)

private theorem value_sum (K : Representative) (ν : ℕ) (hn : (ν : ℝ) ≠ 0)
    (m : ℕ) (b : Fin m → Core K ν hn) (w : Fin m → ℝ → ℝ)
    (t : ℝ) (q : Complement K) :
    valueRead K ν (fun p => ∑ i, w i t • (b i).val p) q =
      ∑ i, w i t • valueRead K ν (b i).val q := by
  apply PiLp.ext
  intro j
  change (∑ i, w i t • (b i).val q) (patchedConeFrame K (ν : ℝ) 1 q j) =
    EuclideanSpace.proj (𝕜 := ℝ) j (∑ i, w i t • valueRead K ν (b i).val q)
  rw [evaluate_sum K ν hn m b w, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

private theorem jet_add (K : Representative) (ν : ℕ) (hn : (ν : ℝ) ≠ 0)
    (a b c : Core K ν hn) (hc : c.val = a.val + b.val) (q : Complement K) :
    jetRead K ν hn c.val q = jetRead K ν hn a.val q + jetRead K ν hn b.val q := by
  have hs := c.property.1
  rw [hc] at hs ⊢
  apply PiLp.ext
  intro ij
  exact frameJet_add K ν hn a.val b.val a.property.1 b.property.1 hs q ij.1 ij.2

private theorem jet_scale (K : Representative) (ν : ℕ) (hn : (ν : ℝ) ≠ 0)
    (a c : Core K ν hn) (s : ℝ) (hc : c.val = s • a.val) (q : Complement K) :
    jetRead K ν hn c.val q = s • jetRead K ν hn a.val q := by
  have hs := c.property.1
  rw [hc] at hs ⊢
  apply PiLp.ext
  intro ij
  exact frameJet_smul K ν hn a.val a.property.1 s hs q ij.1 ij.2

private theorem finite_core (K : Representative) (ν : ℕ) (hn : (ν : ℝ) ≠ 0)
    (m : ℕ) (b : Fin m → Core K ν hn) (c : Fin m → ℝ)
    (s : Finset (Fin m)) :
    ∃ a : Core K ν hn, a.val = ∑ i ∈ s, c i • (b i).val ∧
      graphRead K ν hn a = ∑ i ∈ s, c i • graphRead K ν hn (b i) ∧
      ∀ q, jetRead K ν hn a.val q = ∑ i ∈ s, c i • jetRead K ν hn (b i).val q := by
  classical
  have h := the_original_end_scalar_one_form_graph_has_its_actual_linear_core
    K ν (positive_order ν hn) hn
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a, ha, hg⟩ := h.1
    refine ⟨a, by rw [Finset.sum_empty]; exact ha, by rw [Finset.sum_empty]; exact hg, ?_⟩
    intro q
    have hzero : a.val = (0 : ℝ) • a.val := by rw [zero_smul]; exact ha
    have hJ := jet_scale K ν hn a a 0 hzero q
    rw [zero_smul] at hJ
    rw [Finset.sum_empty]
    exact hJ
  | @insert i s hi ih =>
    obtain ⟨a, ha, hg, hj⟩ := ih
    obtain ⟨d, hd, hgd⟩ := h.2.2.1 (c i) (b i)
    obtain ⟨e, he, hge⟩ := h.2.1 d a
    refine ⟨e, ?_, ?_, ?_⟩
    · rw [Finset.sum_insert hi, he, hd, ha]
    · rw [Finset.sum_insert hi]
      change graphRead K ν hn e = graphRead K ν hn d + graphRead K ν hn a at hge
      change graphRead K ν hn d = c i • graphRead K ν hn (b i) at hgd
      rw [hge, hgd, hg]
    · intro q
      rw [Finset.sum_insert hi, jet_add K ν hn d a e he q,
        jet_scale K ν hn (b i) d (c i) hd q, hj q]

private theorem uniform_support (m : ℕ) (w : Fin m → ℝ → ℝ)
    (hw : ∀ i, HasCompactSupport (w i) ∧ tsupport (w i) ⊆ Ioi 1) :
    let S := ⋃ i, tsupport (w i)
    IsCompact S ∧ S ⊆ Ioi 1 ∧ ∀ t ∉ S, ∀ᶠ u in 𝓝 t, ∀ i, w i u = 0 := by
  intro S
  have hS : IsCompact S := isCompact_iUnion fun i => (hw i).1
  refine ⟨hS, iUnion_subset fun i => (hw i).2, ?_⟩
  intro t ht
  filter_upwards [hS.isClosed.isOpen_compl.mem_nhds ht] with u hu
  intro i
  have hi : u ∉ tsupport (w i) := fun h => hu (mem_iUnion.mpr ⟨i,h⟩)
  exact (notMem_tsupport_iff_eventuallyEq.mp hi).eq_of_nhds

private theorem fixed_tangent_time (m : ℕ) (w : Fin m → ℝ → ℝ)
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (S : Set ℝ) (hS : IsCompact S)
    (hzero : ∀ t ∉ S, ∀ᶠ u in 𝓝 t, ∀ i, w i u = 0)
    (c : Fin m → ℝ) :
    let f := fun t => ∑ i, w i t * c i
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ S ∧
      ∀ t, HasDerivAt f (∑ i, deriv (w i) t * c i) t := by
  intro f
  have hs : tsupport f ⊆ S := by
    intro t ht
    by_contra h
    revert ht
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [hzero t h] with u hu
    change (∑ i, w i u * c i) = 0
    exact Finset.sum_eq_zero fun i _ => by rw [hu i, zero_mul]
  refine ⟨?_, hS.of_isClosed_subset (isClosed_tsupport f) hs, hs, ?_⟩
  · exact ContDiff.sum fun i _ => (hw i).mul contDiff_const
  · intro t
    exact HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i u => w i u * c i)
      fun i _ => (((hw i).differentiable (by simp) t).hasDerivAt).mul_const (c i)

private theorem smooth_frame_sum (K : Representative) (ν : ℕ) (hn : (ν : ℝ) ≠ 0)
    (m : ℕ) (b : Fin m → Core K ν hn) (w : Fin m → ℝ → ℝ)
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (j : Fin 3) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 3)) 𝓘(ℝ,ℝ) ∞
      (fun z : ℝ × Complement K =>
        valueRead K ν (fun p => ∑ i, w i z.1 • (b i).val p) z.2 j) := by
  let F := fun q : Complement K =>
    (⟨q, patchedConeFrame K (ν : ℝ) 1 q j⟩ : Tangents K)
  have hF : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ F :=
    patchedConeFrame_contMDiff K hn 1 j
  have hpair : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 3)) (𝓘(ℝ,ℝ).prod (𝓡 3).tangent) ∞
      (fun z : ℝ × Complement K => (z.1, F z.2)) :=
    contMDiff_fst.prodMk (hF.comp contMDiff_snd)
  exact (smooth_sum K ν hn m b w hw).comp hpair

private theorem curl_sum (m : ℕ) (c : Fin m → ℝ)
    (J : Fin m → JetRow) (Y : JetRow) (h : Y = ∑ i, c i • J i) :
    let curl := fun Z : JetRow =>
      (WithLp.toLp 2 ![Z (1,2) - Z (2,1), Z (2,0) - Z (0,2),
        Z (0,1) - Z (1,0)] : ValueRow)
    curl Y = ∑ i, c i • curl (J i) := by
  intro curl
  let a : Fin 3 → Fin 3 × Fin 3 := ![(1,2), (2,0), (0,1)]
  let b : Fin 3 → Fin 3 × Fin 3 := ![(2,1), (0,2), (1,0)]
  have he (Z : JetRow) (j : Fin 3) : curl Z j = Z (a j) - Z (b j) := by
    fin_cases j <;> rfl
  apply PiLp.ext
  intro j
  let p : ValueRow →L[ℝ] ℝ := EuclideanSpace.proj j
  let f : JetRow →L[ℝ] ℝ := EuclideanSpace.proj (a j)
  let g : JetRow →L[ℝ] ℝ := EuclideanSpace.proj (b j)
  change curl Y j = p (∑ i, c i • curl (J i))
  rw [he]
  change f Y - g Y = _
  rw [h, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, map_smul, ← smul_sub]
  exact congrArg (fun r : ℝ => c i • r) (he (J i) j).symm

set_option maxHeartbeats 10000000 in
theorem finite_time_end_core_sums_recover_their_actual_smooth_spatial_forms :
  ∀ (K : Representative) (ν : ℕ) (hn : (ν : ℝ) ≠ 0)
    (m : ℕ) (b : Fin m → Core K ν hn) (w : Fin m → ℝ → ℝ)
    (_hw : ∀ i, ContDiff ℝ ∞ (w i) ∧ HasCompactSupport (w i) ∧ tsupport (w i) ⊆ Ioi 1),
  let A := fun (t : ℝ) (q : Complement K) => ∑ i, w i t • (b i).val q
  let T := TangentBundle (𝓡 3) (Complement K)
  let S := ⋃ i, tsupport (w i)
  IsCompact S ∧ S ⊆ Ioi 1 ∧
  (∀ t ∉ S, ∀ᶠ u in 𝓝 t, (∀ i, w i u = 0) ∧ A u = 0) ∧
  (∀ t : ℝ, t ≤ 1 → ∀ᶠ u in 𝓝 t, A u = 0) ∧
  ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 3).tangent) 𝓘(ℝ,ℝ) ∞
    (fun z : ℝ × T => A z.1 z.2.proj z.2.2) ∧
  (∀ (t : ℝ) (q : Complement K) (v : TangentSpace (𝓡 3) q),
    A t q v = ∑ i, w i t * (b i).val q v) ∧
  (∀ (t : ℝ) (q : Complement K),
    valueRead K ν (A t) q = ∑ i, w i t • valueRead K ν (b i).val q) ∧
  (∀ (t : ℝ) (q : Complement K),
    jetRead K ν hn (A t) q = ∑ i, w i t • jetRead K ν hn (b i).val q) ∧
  (∀ (t : ℝ) (q : Complement K),
    let curl := fun a : Covector K =>
      let J := jetRead K ν hn a q
      (WithLp.toLp 2 ![J (1,2) - J (2,1), J (2,0) - J (0,2),
        J (0,1) - J (1,0)] : ValueRow)
    curl (A t) = ∑ i, w i t • curl (b i).val) ∧
  (∀ t, ∃ a : Core K ν hn, a.val = A t ∧
    graphRead K ν hn a = ∑ i, w i t • graphRead K ν hn (b i)) ∧
  (∀ j : Fin 3, ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 3)) 𝓘(ℝ,ℝ) ∞
    (fun z : ℝ × Complement K => valueRead K ν (A z.1) z.2 j)) ∧
  (∀ (q : Complement K) (v : TangentSpace (𝓡 3) q),
    ContDiff ℝ ∞ (fun t => A t q v) ∧ HasCompactSupport (fun t => A t q v) ∧
    tsupport (fun t => A t q v) ⊆ S ∧
    ∀ t, HasDerivAt (fun u => A u q v) (∑ i, deriv (w i) t * (b i).val q v) t) ∧
  (∀ (t : ℝ) (q : Complement K) (j : Fin 3),
    HasDerivAt (fun u => valueRead K ν (A u) q j)
      (∑ i, deriv (w i) t * valueRead K ν (b i).val q j) t) ∧
  (∀ (t : ℝ) (z y : T) (u v : ℝ),
    u * A t y.proj y.2 - v * A t z.proj z.2 =
      ∑ i, w i t * (u * (b i).val y.proj y.2 - v * (b i).val z.proj z.2)) := by
  classical
  intro K ν hn m b w hw A T S
  have hd : ∀ i, ContDiff ℝ ∞ (w i) := fun i => (hw i).1
  obtain ⟨hS, hsub, hz⟩ := uniform_support m w (fun i => (hw i).2)
  have hvanish (t : ℝ) (ht : t ∉ S) :
      ∀ᶠ u in 𝓝 t, (∀ i, w i u = 0) ∧ A u = 0 := by
    filter_upwards [hz t ht] with u hu
    refine ⟨hu, ?_⟩
    funext q
    change (∑ i, w i u • (b i).val q) = 0
    exact Finset.sum_eq_zero fun i _ => by rw [hu i, zero_smul]
  have hleft (t : ℝ) (ht : t ≤ 1) : ∀ᶠ u in 𝓝 t, A u = 0 := by
    have hout : t ∉ S := fun h => (not_lt_of_ge ht) (hsub h)
    exact (hvanish t hout).mono fun _ h => h.2
  have heval (t : ℝ) (q : Complement K) (v : TangentSpace (𝓡 3) q) :
      A t q v = ∑ i, w i t * (b i).val q v :=
    evaluate_sum K ν hn m b w t q v
  have hcore (t : ℝ) :
      ∃ a : Core K ν hn, a.val = A t ∧
        graphRead K ν hn a = ∑ i, w i t • graphRead K ν hn (b i) ∧
        ∀ q, jetRead K ν hn a.val q = ∑ i, w i t • jetRead K ν hn (b i).val q := by
    obtain ⟨a, ha, hg, hj⟩ := finite_core K ν hn m b (fun i => w i t) Finset.univ
    refine ⟨a, ?_, hg, hj⟩
    rw [ha]
    funext p
    rw [Finset.sum_apply]
    rfl
  refine ⟨hS, hsub, hvanish, hleft, smooth_sum K ν hn m b w hd,
    heval, value_sum K ν hn m b w, ?_, ?_, ?_, smooth_frame_sum K ν hn m b w hd, ?_, ?_, ?_⟩
  · intro t q
    obtain ⟨a, ha, _, hj⟩ := hcore t
    rw [← ha]
    exact hj q
  · intro t q
    obtain ⟨a, ha, _, hj⟩ := hcore t
    rw [← ha]
    exact curl_sum m (fun i => w i t) (fun i => jetRead K ν hn (b i).val q)
      (jetRead K ν hn a.val q) (hj q)
  · intro t
    obtain ⟨a, ha, hg, _⟩ := hcore t
    exact ⟨a, ha, hg⟩
  · intro q v
    have hfun : (fun t => A t q v) = fun t => ∑ i, w i t * (b i).val q v :=
      funext fun t => heval t q v
    rw [hfun]
    exact fixed_tangent_time m w hd S hS hz (fun i => (b i).val q v)
  · intro t q j
    let v := patchedConeFrame K (ν : ℝ) 1 q j
    have hfun : (fun t => A t q v) = fun t => ∑ i, w i t * (b i).val q v :=
      funext fun t => heval t q v
    change HasDerivAt (fun u => A u q v) (∑ i, deriv (w i) t * (b i).val q v) t
    rw [hfun]
    exact (fixed_tangent_time m w hd S hS hz (fun i => (b i).val q v)).2.2.2 t
  · intro t z y u v
    rw [heval, heval, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

end KnotHolonomy.ProofExecution20261113.OriginalFiniteTimeEndCoreSumsRecoverTheirActualSmoothSpatialForms
