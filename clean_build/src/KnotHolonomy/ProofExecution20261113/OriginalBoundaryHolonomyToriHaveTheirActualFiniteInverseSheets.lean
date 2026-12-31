import KnotHolonomy.FullContracts20261013.CobordismPerturbations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

noncomputable section
open Set Filter Function Manifold
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualFiniteInverseSheets

private abbrev X := ℝ × ℂ
private abbrev Y := Model 3
private abbrev IX := 𝓘(ℝ, X)
private abbrev IY := 𝓡 3
private def diskStrip : Set X := {z | ‖z.2‖ < 1}

private theorem diskStrip_open : IsOpen diskStrip :=
  isOpen_lt continuous_snd.norm continuous_const

private theorem coordinate_jet (K : Representative) (q : X → Complement K)
    (base : Complement K) (a : X)
    (hm : ContMDiffAt IX IY ∞ q a)
    (hi : Injective (mfderiv IX IY q a))
    (ha : q a ∈ (chartAt Y base).source) :
    let f : X → Y := chartAt Y base ∘ q
    ContDiffAt ℝ ∞ f a ∧ ∃ L : X ≃L[ℝ] Y, HasFDerivAt f (L : X →L[ℝ] Y) a := by
  let c := chartAt Y base
  let f : X → Y := c ∘ q
  have hc : ContMDiffAt IY IY ∞ (c : Complement K → Y) (q a) :=
    (contMDiffOn_chart (I := IY) (n := ∞) (x := base)).contMDiffAt (c.open_source.mem_nhds ha)
  have hf : ContMDiffAt IX IY ∞ f a := hc.comp a hm
  have hf' : ContDiffAt ℝ ∞ f a := hf.contDiffAt
  have hInv : ContMDiffAt IY IY ∞ (c.symm : Y → Complement K) (f a) :=
    (contMDiffOn_chart_symm (I := IY) (n := ∞) (x := base)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source ha))
  have hEq : q =ᶠ[𝓝 a] c.symm ∘ f := by
    filter_upwards [hm.continuousAt.eventually_mem (c.open_source.mem_nhds ha)] with z hz
    exact (c.left_inv hz).symm
  have hComp : Injective (mfderiv IX IY (c.symm ∘ f) a) := by
    intro v w h
    apply hi
    rw [hEq.mfderiv_eq (I := IX) (I' := IY)]
    simp only [ContinuousLinearMap.comp_apply, h]
  have hCoord : Injective (mfderiv IX IY f a) := by
    intro v w h
    apply hComp
    rw [mfderiv_comp a (hInv.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
    simp only [ContinuousLinearMap.comp_apply, h]
  have hinj : Injective (fderiv ℝ f a) := by
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) a
    intro v w hvw
    apply e.symm.injective
    apply hCoord
    rw [mfderiv_eq_fderiv]
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f a)).symm
        ((fderiv ℝ f a) (e (e.symm v))) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f a)).symm
        ((fderiv ℝ f a) (e (e.symm w)))
    simp only [ContinuousLinearEquiv.apply_symm_apply, hvw]
  have hd : Module.finrank ℝ X = Module.finrank ℝ Y := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
    simp [Y, Model]
  have hsurj : Surjective (fderiv ℝ f a) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := (fderiv ℝ f a).toLinearMap)).mp hinj
  let L : X ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective (fderiv ℝ f a)
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨hf', L, ?_⟩
  rw [ContinuousLinearEquiv.coe_ofBijective]
  exact (hf'.differentiableAt (by simp)).hasFDerivAt

private structure Sheet (K : Representative) (q : X → Complement K) where
  homeo : OpenPartialHomeomorph X (Complement K)
  patch : Set X
  open_patch : IsOpen patch
  compact_closure : IsCompact (closure patch)
  closure_subset : closure patch ⊆ homeo.source
  source_inside : homeo.source ⊆ diskStrip
  value : EqOn homeo q homeo.source
  smooth_forward : ContMDiffOn IX IY ∞ q homeo.source
  smooth_inverse : ContMDiffOn IY IX ∞ homeo.symm homeo.target

private theorem make_sheet (K : Representative) (q : X → Complement K)
    (hm : ∀ a ∈ diskStrip, ContMDiffAt IX IY ∞ q a)
    (hi : ∀ a ∈ diskStrip, Injective (mfderiv IX IY q a))
    (a : X) (ha : a ∈ diskStrip) : ∃ W : Sheet K q, a ∈ W.patch := by
  let c := chartAt Y (q a)
  let f : X → Y := c ∘ q
  let s : Set X := diskStrip ∩ q ⁻¹' c.source
  have hs : IsOpen s := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact inter_mem (diskStrip_open.mem_nhds hz.1)
      ((hm z hz.1).continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hz.2))
  have has : a ∈ s := ⟨ha, mem_chart_source Y (q a)⟩
  have hjet (z : X) (hz : z ∈ s) :
      ContDiffAt ℝ ∞ f z ∧ ∃ L : X ≃L[ℝ] Y, HasFDerivAt f (L : X →L[ℝ] Y) z :=
    coordinate_jet K q (q a) z (hm z hz.1) (hi z hz.1) hz.2
  obtain ⟨hf, L, hL⟩ := hjet a has
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hf.toOpenPartialHomeomorph f hL hn
  let g := e.restr s
  let H := g.trans c.symm
  have he : (e : X → Y) = f := rfl
  have hg : (g : X → Y) = f := he
  have haH : a ∈ H.source := by
    change a ∈ (g.trans c.symm).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · change a ∈ (e.restr s).source
      rw [e.restr_source' _ hs]
      exact ⟨hf.mem_toOpenPartialHomeomorph_source hL hn, has⟩
    · change g a ∈ c.target
      rw [hg]
      exact c.map_source has.2
  have hSource : H.source ⊆ s := by
    intro z hz
    have hz' : z ∈ (e.restr s).source := hz.1
    rw [e.restr_source' _ hs] at hz'
    exact hz'.2
  have hval : EqOn H q H.source := by
    intro z hz
    change c.symm (g z) = q z
    rw [hg]
    exact c.left_inv (hSource hz).2
  have hForward : ContMDiffOn IX IY ∞ q H.source :=
    fun z hz => (hm z (hSource hz).1).contMDiffWithinAt
  have hReverse : ContMDiffOn IY IX ∞ (H.symm : Complement K → X) H.target := by
    intro p hp
    have hps : p ∈ c.source := hp.1
    have hpt : c p ∈ g.target := hp.2
    have hpte : c p ∈ e.target := hpt.1
    have hsx : e.symm (c p) ∈ s := hSource (H.map_target hp)
    obtain ⟨hx, D, hD⟩ := hjet (e.symm (c p)) hsx
    rw [← he] at hx hD
    have hEinv : ContDiffAt ℝ ∞ (e.symm : Y → X) (c p) :=
      e.contDiffAt_symm hpte hD hx
    have hchart : ContMDiffAt IY IY ∞ (c : Complement K → Y) p :=
      (contMDiffOn_chart (I := IY) (n := ∞) (x := q a)).contMDiffAt (c.open_source.mem_nhds hps)
    exact (hEinv.contMDiffAt.comp p hchart).contMDiffWithinAt
  obtain ⟨r, hr, hrH⟩ := Metric.isOpen_iff.mp H.open_source a haH
  let U := Metric.ball a (r / 2)
  have hcl : closure U ⊆ Metric.closedBall a (r / 2) :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hcpt : IsCompact (closure U) :=
    (isCompact_closedBall a (r / 2)).of_isClosed_subset isClosed_closure hcl
  have hsubset : closure U ⊆ H.source :=
    hcl.trans ((Metric.closedBall_subset_ball (by linarith)).trans hrH)
  exact ⟨⟨H, U, Metric.isOpen_ball, hcpt, hsubset, fun z hz => (hSource hz).1, hval, hForward, hReverse⟩,
    Metric.mem_ball_self (by positivity)⟩

private theorem finite_support_fiber {X' Z : Type*} {n : ℕ}
    (q : X' → Z) (support : Set X') (U : Fin n → Set X')
    (hcov : support ⊆ ⋃ j, U j) (hinj : ∀ j, InjOn q (U j)) (p : Z) :
    let fiber := {z ∈ support | q z = p}
    fiber.Finite ∧ fiber.ncard ≤ n := by
  classical
  let fiber := {z ∈ support | q z = p}
  have hex (z : fiber) : ∃ j, z.val ∈ U j := mem_iUnion.mp (hcov z.property.1)
  choose label hlabel using hex
  have hlabel_inj : Injective label := by
    intro x y h
    apply Subtype.ext
    exact hinj (label x) (hlabel x) (h ▸ hlabel y) (x.property.2.trans y.property.2.symm)
  refine ⟨@Set.toFinite X' fiber (Finite.of_injective label hlabel_inj), ?_⟩
  simpa only [Nat.card_coe_set_eq, Nat.card_fin] using Nat.card_le_card_of_injective label hlabel_inj

private theorem periodic_in_unit_interval {Z : Type*} (v : ℝ → Z)
    (hv : Function.Periodic v 1) (t : ℝ) : ∃ τ ∈ Icc (0 : ℝ) 1, v t = v τ := by
  let τ := t - (⌊t⌋ : ℤ)
  refine ⟨τ, ⟨sub_nonneg.mpr (Int.floor_le t), ?_⟩, ?_⟩
  · have h := Int.lt_floor_add_one t
    dsimp only [τ]
    linarith
  · simpa only [mul_one, τ] using (hv.sub_int_mul_eq (x := t) ⌊t⌋).symm


theorem the_same_original_boundary_holonomy_tori_have_their_actual_finite_inverse_sheets :
  ∀ (K : Representative) (P : IntrinsicGenerator K) (ρ : ℝ), 0 ≤ ρ → ρ < 1 →
    let support := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ
    ∀ i : Fin P.arity,
      let q := P.tori.q i
      IsCompact (q '' support) ∧
      (∀ t : ℝ, ∀ z : ℂ, ‖z‖ ≤ ρ → ∃ τ ∈ Set.Icc (0 : ℝ) 1, q (t,z) = q (τ,z)) ∧
      ∃ (n : ℕ) (H : Fin n → OpenPartialHomeomorph (ℝ × ℂ) (Complement K))
        (U : Fin n → Set (ℝ × ℂ)),
        support ⊆ ⋃ j, U j ∧
        (∀ j, IsOpen (U j) ∧ IsCompact (closure (U j)) ∧
          closure (U j) ⊆ (H j).source ∧
          (H j).source ⊆ {tz : ℝ × ℂ | ‖tz.2‖ < 1} ∧
          Set.EqOn (H j) q (H j).source ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ q (H j).source ∧
          ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (H j).symm (H j).target ∧
          (∀ p ∈ (H j).target, q ((H j).symm p) = p) ∧
          ∀ tz ∈ (H j).source, (H j).symm (q tz) = tz) ∧
        ∀ p : Complement K,
          let fiber := {tz ∈ support | q tz = p}
          fiber.Finite ∧ fiber.ncard ≤ n := by
  intro K P ρ hρ hρ1
  dsimp only
  intro i
  let support : Set X := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ
  let q := P.tori.q i
  have hc : IsCompact support := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hnorm (z : X) (hz : z ∈ support) : ‖z.2‖ ≤ ρ := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hStrip : support ⊆ diskStrip := fun z hz => (hnorm z hz).trans_lt hρ1
  have hSmooth (z : X) (hz : z ∈ diskStrip) : ContMDiffAt IX IY ∞ q z :=
    P.tori.smooth_at i z.1 z.2 hz.le
  have hImm (z : X) (hz : z ∈ diskStrip) : Injective (mfderiv IX IY q z) :=
    P.tori.immersion i z.1 z.2 hz.le
  have hImage : IsCompact (q '' support) :=
    hc.image_of_continuousOn (fun z hz => (hSmooth z (hStrip hz)).continuousAt.continuousWithinAt)
  have hPeriod (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ ρ) :
      ∃ τ ∈ Icc (0 : ℝ) 1, q (t,z) = q (τ,z) :=
    periodic_in_unit_interval (fun u => q (u,z))
      (fun u => P.tori.periodic i u z (hz.trans hρ1.le)) t
  refine ⟨hImage, hPeriod, ?_⟩
  classical
  have hlocal (z : support) : ∃ W : Sheet K q, z.val ∈ W.patch :=
    make_sheet K q hSmooth hImm z.val (hStrip z.property)
  choose W hW using hlocal
  have hcovAll : support ⊆ ⋃ z : support, (W z).patch := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩, hW ⟨z,hz⟩⟩
  obtain ⟨T,hT⟩ := hc.elim_finite_subcover (fun z : support => (W z).patch) (fun z => (W z).open_patch) hcovAll
  let n := Fintype.card (↥T)
  let e : Fin n ≃ ↥T := (Fintype.equivFin (↥T)).symm
  let H : Fin n → OpenPartialHomeomorph X (Complement K) := fun j => (W (e j).val).homeo
  let U : Fin n → Set X := fun j => (W (e j).val).patch
  have hcov : support ⊆ ⋃ j, U j := by
    intro z hz
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hT hz)
    obtain ⟨haT,haz⟩ := mem_iUnion.mp ha
    refine mem_iUnion.mpr ⟨e.symm ⟨a,haT⟩, ?_⟩
    simpa only [U,e.apply_symm_apply] using haz
  refine ⟨n,H,U,hcov,?_,?_⟩
  · intro j
    let Wj := W (e j).val
    refine ⟨Wj.open_patch, Wj.compact_closure, Wj.closure_subset, Wj.source_inside,
      Wj.value, Wj.smooth_forward, Wj.smooth_inverse, ?_, ?_⟩
    · intro p hp
      change q (Wj.homeo.symm p) = p
      exact (Wj.value (Wj.homeo.map_target hp)).symm.trans (Wj.homeo.right_inv hp)
    · intro z hz
      change Wj.homeo.symm (q z) = z
      exact (congrArg Wj.homeo.symm (Wj.value hz).symm).trans (Wj.homeo.left_inv hz)
  · intro p
    apply finite_support_fiber q support U hcov _ p
    intro j x hx y hy heq
    let Wj := W (e j).val
    have hxs := Wj.closure_subset (subset_closure hx)
    have hys := Wj.closure_subset (subset_closure hy)
    exact Wj.homeo.injOn hxs hys ((Wj.value hxs).trans (heq.trans (Wj.value hys).symm))

#print axioms the_same_original_boundary_holonomy_tori_have_their_actual_finite_inverse_sheets

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualFiniteInverseSheets
