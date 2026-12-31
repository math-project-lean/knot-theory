import KnotHolonomy.ProofExecution20261113.OriginalFiniteCompactOrbitPatchesExcludeOneBoundary
import KnotHolonomy.ProofExecution20261113.OriginalTheProtectedArcAndOneRegularSetKeepAllRetainedPoints
import KnotHolonomy.ProofExecution20261113.OriginalTheFredholmCoordinatesCompactifyOnlyTheChosenPerturbationSequence
import KnotHolonomy.ProofExecution20261113.OriginalTheSameImplicitReturnIsSmoothOnAnOpenOrbitWindow

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 25000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 45000000

open Set Function Filter WithLp
open scoped Topology ContDiff BigOperators InnerProductSpace
open Topology TopologicalSpace
open scoped NNReal
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113
open OriginalFiniteCompactOrbitPatchesExcludeOneBoundary
open private common from KnotHolonomy.ProofExecution20261113.OriginalTheProtectedArcAndOneRegularSetKeepAllRetainedPoints
open private expToNNRealChart from
  KnotHolonomy.ProofExecution20261113.OriginalASDRankedCompactificationHasItsExactBoundary
open OriginalTheFredholmCoordinatesCompactifyOnlyTheChosenPerturbationSequence
open private chart_of_one_lift fiber_compact chart_of_regular_window from KnotHolonomy.ProofExecution20261113.OriginalFiniteCompactOrbitPatchesExcludeOneBoundary
open private open_product_window from KnotHolonomy.ProofExecution20261113.OriginalTheSameImplicitReturnIsSmoothOnAnOpenOrbitWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoFiniteCoversExcludeAnIsolatedBoundaryRay

universe u v

section

variable {Q : Type u} [TopologicalSpace Q] [T2Space Q]

/-- Compact pieces are chosen after the common perturbation sequence. A window
    need only supply charts for its own points of *any* union of such pieces.
    Ordinary slice coordinates, kernels, directions and their dimensions do not
    occur in this interface. -/
private def Patch (Z : Q → Perturbation → Prop) (b a : Q) : Prop :=
  ∃ (O : Set (Q × Perturbation)) (G : Set Perturbation),
    IsOpen O ∧ (a,0) ∈ O ∧ IsGδ G ∧ Dense G ∧
    ∀ K : Set Perturbation, IsCompact K →
    ∃ T : Set (Q × Perturbation), IsCompact T ∧
      (∀ x ∈ T, x.2 ∈ K ∧ Z x.1 x.2) ∧
      (∀ q p, p ∈ K → (q,p) ∈ O → Z q p → (q,p) ∈ T) ∧
      ∀ p ∈ K, p ∈ G → ∀ N : Set Q,
        (∀ q ∈ N, Z q p) → (∀ q, (q,p) ∈ T → q ∈ N) →
        ∀ m : N, (m.val,p) ∈ O →
          (m.val = b → ∃ r : OpenPartialHomeomorph N NNReal, m ∈ r.source ∧ r m = 0) ∧
          (m.val ≠ b → ∃ c : OpenPartialHomeomorph N ℝ, m ∈ c.source)

private theorem exclude_patches
    (Z : Q → Perturbation → Prop) (M : Set Q) (b : Q)
    (hc : IsCompact M) (hz : ∀ q, Z q 0 ↔ q ∈ M)
    (hb : ∀ p, Z b p) (hall : ∀ m ∈ M, Patch Z b m) : False := by
  classical
  have h (m : M) : Patch Z b m.val := hall m.val m.property
  unfold Patch at h
  choose O G ho ha hg hd hT using h
  let V := fun m : M => {q | (q,(0:Perturbation)) ∈ O m}
  have hv (m : M) : IsOpen (V m) :=
    (ho m).preimage (continuous_id.prodMk continuous_const)
  have hcover : M ⊆ ⋃ m, V m := fun q hq => mem_iUnion.mpr ⟨⟨q,hq⟩,ha _⟩
  obtain ⟨I,hI⟩ := hc.elim_finite_subcover V hv hcover
  let W := fun i : ↥I => O i.val
  have hw (q : Q) (hq : q ∈ M) : (q,(0:Perturbation)) ∈ ⋃ i, W i := by
    obtain ⟨m,hm,hq'⟩ := mem_iUnion₂.mp (hI hq)
    exact mem_iUnion.mpr ⟨⟨m,hm⟩,hq'⟩
  obtain ⟨p,hlim,hp⟩ := common (fun i : ↥I => G i.val)
    (fun i => hg i.val) (fun i => hd i.val)
  let K : Set Perturbation := insert 0 (range p)
  have hK : IsCompact K := hlim.isCompact_insert_range
  choose T ht hs hfill hchart using fun i : ↥I => hT i.val K hK
  have hinside (x : Q × Perturbation) (hmem : x ∈ ⋃ i, T i) : x.2 ∈ K ∧ Z x.1 x.2 := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
    exact hs i x hi
  have h0 (q : Q) (hq : (q,(0:Perturbation)) ∈ ⋃ i, T i) : (q,(0:Perturbation)) ∈ ⋃ i, W i :=
    hw q ((hz q).mp (hinside _ hq).2)
  have hagree (i : ↥I) (x : Q × Perturbation) (hx : x ∈ ⋃ j, T j) (ho' : x ∈ W i) :
      x ∈ T i := hfill i x.1 x.2 (hinside _ hx).1 ho' (hinside _ hx).2
  have hneg := finite_compact_orbit_patches_exclude_one_boundary
    (0:Perturbation) T W T ht (fun i => ho i.val) h0 hagree
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hw b ((hz b).mp (hb 0)))
  have hkeep : ∀ᶠ n in atTop, (b,p n) ∈ W j :=
    (tendsto_const_nhds.prodMk_nhds hlim) ((ho j.val).mem_nhds hj)
  obtain ⟨n,hn,hj'⟩ := ((hlim.eventually hneg).and hkeep).exists
  let N : Set Q := {q | (q,p n) ∈ ⋃ i, T i}
  have hpn : p n ∈ K := Or.inr ⟨n,rfl⟩
  have hN (q : Q) (hq : q ∈ N) : Z q (p n) := (hinside _ hq).2
  have hinto (i : ↥I) (q : Q) (hq : (q,p n) ∈ T i) : q ∈ N :=
    mem_iUnion.mpr ⟨i,hq⟩
  let z : N := ⟨b,hinto j b (hfill j b (p n) hpn hj' (hb _))⟩
  obtain ⟨r,hr,he⟩ := (hchart j _ hpn (hp j n) N hN (hinto j) z hj').1 rfl
  refine hn z r hr he ?_
  intro m hm i hi _ _
  exact (hchart i _ hpn (hp i n) N hN (hinto i) m hi).2 (fun hh => hm (Subtype.ext hh))

/-- A bundle of columns chosen on a single open set before the global
    perturbation is fixed. 'Directions' may be the subtype of actual smooth,
    equivariant, first-slot-zero columns supported away from the origin. -/
private def Covers {Directions : Type v}
    (zeros : ∀ n : ℕ, (Fin n → Directions) → Q → Perturbation → Prop)
    (b m : Q) (k : ℕ) (c : Fin k → Directions) : Prop :=
  ∀ (n : ℕ) (H : Fin n → Directions) (σ : Fin k → Fin n),
    Function.Injective σ → (∀ j, H (σ j) = c j) → Patch (zeros n H) b m

/-- The central patch is independent of the parameter on an open ambient
    neighbourhood of b. All positive radii in that patch have real charts. -/
private theorem ray_patch (Z : Q → Perturbation → Prop) (M : Set Q) (b : Q)
    (φ : NNReal → Q) (d : NNReal) (hd : 0 < d)
    (hz : φ 0 = b) (hi : InjOn φ (Iic d))
    (hop : IsOpen {m : M | m.val ∈ φ '' Iio d})
    (e : Iio d ≃ₜ {m : M | m.val ∈ φ '' Iio d})
    (he : ∀ t, (e t).val.val = φ t.val)
    (V : Set Q) (hV : IsOpen V) (hb : b ∈ V)
    (hZ : ∀ q ∈ V, ∀ p, Z q p ↔ q ∈ M) :
    Patch Z b b := by
  let j : Iio d → M := fun t => (e t).val
  have hjo : IsOpenMap j := hop.isOpenMap_subtype_val.comp e.isOpenMap
  have hφ : ContinuousOn φ (Iio d) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h : Continuous (fun t : Iio d => (e t).val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp e.continuous)
    exact h.congr (fun t => he t)
  have hs : Iio d ∩ φ ⁻¹' V ∈ 𝓝 (0:NNReal) :=
    inter_mem (Iio_mem_nhds hd)
      ((hφ.continuousAt (Iio_mem_nhds hd)).preimage_mem_nhds
        (hV.mem_nhds (by rw [hz]; exact hb)))
  obtain ⟨c,hc,hcs⟩ := exists_Ico_subset_of_mem_nhds hs ⟨d,hd⟩
  obtain ⟨a,ha,hac⟩ := exists_between hc
  let D := Icc (0:NNReal) a
  let W := Iio a
  have hsub (x : NNReal) (hx : x ∈ D) : x ∈ Iio d ∧ φ x ∈ V :=
    hcs ⟨hx.1,hx.2.trans_lt hac⟩
  have hWD (x : NNReal) (hx : x ∈ W) : x ∈ D := ⟨zero_le,le_of_lt hx⟩
  have hφD : ContinuousOn φ D := hφ.mono (fun x hx => (hsub x hx).1)
  have hφW : ContinuousOn φ W := hφD.mono (fun x => hWD x)
  have hji : InjOn φ D := hi.mono (show D ⊆ Iic d from fun x hx => mem_Iic.mpr (le_of_lt (mem_Iio.mp (hsub x hx).1)))
  have hinto (x : NNReal) (hx : x ∈ D) : φ x ∈ M :=
    by
      let t : Iio d := ⟨x,(hsub x hx).1⟩
      have h : φ x = (e t).val.val := (he t).symm
      rw [h]
      exact (e t).val.property
  let S := (Subtype.val : Iio d → NNReal) ⁻¹' W
  have hs' : IsOpen S := isOpen_Iio.preimage continuous_subtype_val
  obtain ⟨U,hU,hj⟩ :=
    (isOpen_induced_iff (f := (Subtype.val : M → Q))).mp (hjo S hs')
  have hUb : b ∈ U := by
    have h : j ⟨0,hd⟩ ∈ (Subtype.val : M → Q) ⁻¹' U := by
      rw [hj]
      exact ⟨_,ha,rfl⟩
    have he' : (j ⟨0,hd⟩).val = b := (he _).trans hz
    rw [← he']
    exact h
  have hsmall (q : Q) (hm : q ∈ M) (hu : q ∈ U) :
      ∃ x ∈ D, x ∈ W ∧ φ x = q := by
    have hh : (⟨q,hm⟩ : M) ∈ j '' S := by rw [← hj]; exact hu
    obtain ⟨x,hx,hq⟩ := hh
    exact ⟨x.val,hWD _ hx,hx,(he x).symm.trans (congrArg Subtype.val hq)⟩
  let O := U ∩ V
  have hO : IsOpen O := hU.inter hV
  refine ⟨O ×ˢ univ, univ,hO.prod isOpen_univ,⟨⟨hUb,hb⟩,mem_univ _⟩,isOpen_univ.isGδ,dense_univ,?_⟩
  intro K hK
  have hD : IsCompact D := isCompact_Icc
  refine ⟨(φ '' D) ×ˢ K,(hD.image_of_continuousOn hφD).prod hK,?_,?_,?_⟩
  · rintro ⟨q,p⟩ ⟨⟨x,hx,rfl⟩,hp⟩
    exact ⟨hp,(hZ _ (hsub x hx).2 p).mpr (hinto _ hx)⟩
  · intro q p hp ho hq
    obtain ⟨x,hx,_,h⟩ := hsmall q ((hZ _ ho.1.2 p).mp hq) ho.1.1
    exact ⟨⟨x,hx,h⟩,hp⟩
  · intro p hp _ N hn hmem m hm
    have hcover : N ∩ O ⊆ φ '' D := by
      rintro q ⟨hq,ho⟩
      obtain ⟨x,hx,_,h⟩ := hsmall q ((hZ _ ho.2 p).mp (hn _ hq)) ho.1
      exact ⟨x,hx,h⟩
    obtain ⟨x,hx,hw,hq⟩ := hsmall m.val ((hZ _ hm.1.2 p).mp (hn _ m.property)) hm.1.1
    have hmap : MapsTo φ D N := fun y hy => hmem _ ⟨⟨y,hy,rfl⟩,hp⟩
    have hO' : φ x ∈ O := hq.symm ▸ hm.1
    obtain ⟨r,hr,he'⟩ := chart_of_one_lift N O D W (univ : Set NNReal) φ id id
      hD hO isOpen_Iio isOpen_univ hφD hφW hji hmap hcover continuous_id
      continuous_id.continuousOn (fun _ _ _ => ⟨mem_univ _,rfl⟩)
      (fun t _ ht => ⟨hWD _ ht,rfl⟩) x hx hw hO'
    have hm' : (⟨φ x,hmap hx⟩ : N) = m := Subtype.ext hq
    rw [hm'] at hr he'
    have hx0 : r m = x := he'
    constructor
    · intro h
      have hx' : x = 0 := hji hx ⟨le_rfl,ha.le⟩ (hq.trans (h.trans hz.symm))
      exact ⟨r,hr,hx0.trans hx'⟩
    · intro h
      have ht : 0 < r m := lt_of_le_of_ne zero_le (fun h0 => h (by
        rw [← hq,← hx0,← h0,hz]))
      exact ⟨r.trans expToNNRealChart.symm,⟨hr,ht⟩⟩

/-- At a regular zero keep the kernel of the pure derivative as coordinate.
    Its identification with the real line is a final chart composition. -/
private theorem regular_one_point.{w}
  {E : Type v} {Y : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (N U : Set Q) (B C : Set (E × Perturbation)) (p : Perturbation)
    (H : E × Perturbation → Y) (φ : E → Q)
    (hU : IsOpen U) (hB : IsOpen B) (hBC : B ⊆ C) (hφ : Continuous φ) :
    let D := {x : E | (x,p) ∈ C ∧ H (x,p) = 0}
    IsCompact D → InjOn φ D → MapsTo φ D N → N ∩ U ⊆ φ '' D →
    ∀ q : N, q.val ∈ U → ∀ x₀ ∈ D, φ x₀ = q.val → (x₀,p) ∈ B →
    ContDiffAt ℝ 1 H (x₀,p) →
    let A := (fderiv ℝ H (x₀,p)).comp (ContinuousLinearMap.inl ℝ E Perturbation)
    A.IsFredholm → A.index = 1 → Function.Surjective A →
    ∃ c : OpenPartialHomeomorph N ℝ, q ∈ c.source := by
  intro D hD hi hm hc q hq x₀ hx hφx hb hd A hf hidx hs
  obtain ⟨κ,ρ,_,hr,e,he,he₀,_,_⟩ :=
    the_fredholm_coordinates_compactify_only_the_chosen_perturbation_sequence
      E Y Perturbation H (x₀,p) hx.2 hd hf
  have hρ (y : Y) : ρ y = 0 ↔ y = 0 := by
    have hv : (ρ y).val = y := congrArg (fun t : A.range => t.val) (hr ⟨y,hs y⟩)
    exact ⟨fun h => hv.symm.trans (congrArg Subtype.val h),fun h => by rw [h,map_zero]⟩
  obtain ⟨r,hmr,_⟩ := chart_of_regular_window N U B C p H φ κ ρ e
    hU hB hBC hφ κ.continuous hρ he hD hi hm hc q hq x₀ hx hφx hb he₀
  have hzero (y : Y ⧸ A.range) : y = 0 := by
    obtain ⟨z,rfl⟩ := A.range.mkQ_surjective y
    exact (Submodule.Quotient.mk_eq_zero (p := A.range) (x := z)).mpr (hs z)
  let _ : Subsingleton (Y ⧸ A.range) := ⟨fun y z => (hzero y).trans (hzero z).symm⟩
  let _ : FiniteDimensional ℝ A.ker := hf.finite_ker
  have hdim : Module.finrank ℝ A.ker = Module.finrank ℝ ℝ := by
    change (Module.finrank ℝ A.ker : ℤ) - Module.finrank ℝ (Y ⧸ A.range) = 1 at hidx
    have hqzero : Module.finrank ℝ (Y ⧸ A.range) = 0 := Module.finrank_zero_of_subsingleton
    rw [hqzero] at hidx
    rw [Module.finrank_self]
    omega
  let j : A.ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq hdim
  exact ⟨r.trans j.toHomeomorph.toOpenPartialHomeomorph,⟨hmr,mem_univ _⟩⟩

/-- Project one compact coordinate ball at the zero parameter. Its interior
    serves as the common open window; regular coordinates need only be built
    at the eventual parameter, at the actual occupied point. -/
private theorem ordinary_patch.{w}
  {E : Type v} {Y : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (Z : Q → Perturbation → Prop) (b : Q)
    (S : Set E) (φ : E → Q) (hφ : Continuous φ) (hi : InjOn φ S)
    (ho : IsOpenMap (fun v : S => φ v.val))
    (H : E × Perturbation → Y)
    (hZ : ∀ v ∈ S, ∀ p, Z (φ v) p ↔ H (v,p) = 0)
    (v : E) (hne : φ v ≠ b) (hz : H (v,0) = 0)
    (O : Set (E × Perturbation)) (G : Set Perturbation)
    (hop : IsOpen O) (hv : (v,0) ∈ O) (hsub : O ⊆ S ×ˢ Set.univ)
    (hd : ContDiffOn ℝ ∞ H O)
    (hf : ∀ x ∈ O, let A := (fderiv ℝ H x).comp (ContinuousLinearMap.inl ℝ E Perturbation);
      A.IsFredholm ∧ A.index = 1)
    (hg : IsGδ G) (hden : Dense G)
    (hr : ∀ p ∈ G, ∀ x : E, (x,p) ∈ O → H (x,p) = 0 →
      Function.Surjective ((fderiv ℝ H (x,p)).comp (ContinuousLinearMap.inl ℝ E Perturbation))) :
    Patch Z b (φ v) := by
  have hs (t : E × Perturbation) (ht : t ∈ O) : ContDiffAt ℝ 1 H t :=
    (hd.contDiffAt (hop.mem_nhds ht)).of_le (by simp)
  obtain ⟨_,_,_,_,_e,_,_,_,hball⟩ :=
    the_fredholm_coordinates_compactify_only_the_chosen_perturbation_sequence
      E Y Perturbation H (v,0) hz (hs _ hv) (hf _ hv).1
  obtain ⟨r,hr₀,hsmall,hcompact⟩ := hball O (hop.mem_nhds hv)
  let C := Metric.closedBall (v,(0:Perturbation)) r
  let B := Metric.ball (v,(0:Perturbation)) r
  let W := {a : Q × Perturbation | ∃ x : S, x ∈ (univ : Set S) ∧ φ x.val = a.1 ∧
    (x.val,a.2) ∈ B}
  let V := W ∩ Prod.fst ⁻¹' ({b}ᶜ : Set Q)
  have hW : IsOpen W := open_product_window (fun u : S => φ u.val) ho univ isOpen_univ
    Subtype.val continuous_subtype_val.continuousOn B Metric.isOpen_ball
  have hV : IsOpen V := hW.inter (isClosed_singleton.isOpen_compl.preimage continuous_fst)
  have hmem : (φ v,(0:Perturbation)) ∈ V :=
    ⟨⟨⟨v,(hsub hv).1⟩,mem_univ _,rfl,Metric.mem_ball_self hr₀⟩,hne⟩
  refine ⟨V,G,hV,hmem,hg,hden,?_⟩
  intro K hK
  let T₀ := {t : E × Perturbation | t ∈ C ∧ t.2 ∈ K ∧ H t = 0}
  let T := Prod.map φ id '' T₀
  have hT₀ : IsCompact T₀ := hcompact K hK
  have hT : IsCompact T := hT₀.image (hφ.prodMap continuous_id)
  have hc (t : E × Perturbation) (ht : t ∈ C) : t.1 ∈ S := (hsub (hsmall ht).1).1
  refine ⟨T,hT,?_,?_,?_⟩
  · rintro _ ⟨⟨x,p⟩,⟨hx,hp,he⟩,rfl⟩
    exact ⟨hp,(hZ x (hc _ hx) p).mpr he⟩
  · intro q p hp hu hq
    obtain ⟨x,_,hx,hb⟩ := hu.1
    have he : H (x.val,p) = 0 := (hZ _ x.property p).mp (by rw [hx]; exact hq)
    exact ⟨(x.val,p),⟨Metric.ball_subset_closedBall hb,hp,he⟩,Prod.ext hx rfl⟩
  · intro p hp hpg N hN hNt m hm
    let U := {q | (q,p) ∈ V}
    let D := {x : E | (x,p) ∈ C ∧ H (x,p) = 0}
    have hU : IsOpen U := hV.preimage (continuous_id.prodMk continuous_const)
    have hD : IsCompact D := by
      have heq : D = {x : E | (x,p) ∈ T₀} := by
        ext x
        simp only [D,T₀,mem_ofPred_eq,hp,true_and]
      rw [heq]
      exact fiber_compact hT₀ p
    have hdi : InjOn φ D := hi.mono (fun x hx => hc (x,p) hx.1)
    have hdm : MapsTo φ D N :=
      fun x hx => hNt _ ⟨(x,p),⟨hx.1,hp,hx.2⟩,rfl⟩
    have hcover (q : Q) (hq : q ∈ N) (hu : q ∈ U) :
        ∃ x ∈ D, φ x = q ∧ (x,p) ∈ B := by
      obtain ⟨x,_,he,hb⟩ := hu.1
      have hz' : H (x.val,p) = 0 := (hZ _ x.property p).mp (by rw [he]; exact hN _ hq)
      exact ⟨x.val,⟨Metric.ball_subset_closedBall hb,hz'⟩,he,hb⟩
    have hcov : N ∩ U ⊆ φ '' D := by
      rintro q ⟨hq,hu⟩
      obtain ⟨x,hx,he,_⟩ := hcover q hq hu
      exact ⟨x,hx,he⟩
    obtain ⟨x,hx,he,hb⟩ := hcover m.val m.property hm
    have hxo : (x,p) ∈ O := (hsmall hx.1).1
    refine ⟨fun h => False.elim (hm.2 h),fun _ => ?_⟩
    exact regular_one_point N U B C p H φ hU Metric.isOpen_ball Metric.ball_subset_closedBall hφ
      hD hdi hdm hcov m hm x hx he hb (hs _ hxo) (hf _ hxo).1 (hf _ hxo).2
      (hr p hpg x hxo hx.2)

end

theorem finite_columns_and_patches :
    ∀ {Q : Type u} [TopologicalSpace Q] [T2Space Q] {Directions : Type v}
      (zeros : ∀ n : ℕ, (Fin n → Directions) → Q → Perturbation → Prop)
      (M U : Set Q) (b : Q),
    IsCompact M → IsCompact (M \ U) →
    (∀ n H q, zeros n H q 0 ↔ q ∈ M) →
    (∀ n H p, zeros n H b p) →
    let P := fun (Z : Q → Perturbation → Prop) (b a : Q) =>
      ∃ (O : Set (Q × Perturbation)) (G : Set Perturbation),
        IsOpen O ∧ (a,0) ∈ O ∧ IsGδ G ∧ Dense G ∧
        ∀ K : Set Perturbation, IsCompact K →
        ∃ T : Set (Q × Perturbation), IsCompact T ∧
          (∀ x ∈ T, x.2 ∈ K ∧ Z x.1 x.2) ∧
          (∀ q p, p ∈ K → (q,p) ∈ O → Z q p → (q,p) ∈ T) ∧
          ∀ p ∈ K, p ∈ G → ∀ N : Set Q,
            (∀ q ∈ N, Z q p) → (∀ q, (q,p) ∈ T → q ∈ N) →
            ∀ m : N, (m.val,p) ∈ O →
              (m.val = b → ∃ r : OpenPartialHomeomorph N NNReal, m ∈ r.source ∧ r m = 0) ∧
              (m.val ≠ b → ∃ c : OpenPartialHomeomorph N ℝ, m ∈ c.source);
    (∀ n H, P (zeros n H) b b) →
    (∀ m ∈ M ∩ U, m ≠ b → ∀ n H, P (zeros n H) b m) →
    (∀ m ∈ M \ U, ∃ V : Set Q, IsOpen V ∧ m ∈ V ∧
      ∃ (k : ℕ) (c : Fin k → Directions), ∀ q ∈ M ∩ V, ∀ (n : ℕ) (H : Fin n → Directions) (σ : Fin k → Fin n),
          Function.Injective σ → (∀ j, H (σ j) = c j) → P (zeros n H) b q) →
    False := by
  intro Q _ _ Directions zeros M U b hM hc hzero hbase P hbasewin hprotected hactive
  change ∀ m ∈ M \ U, ∃ V : Set Q, IsOpen V ∧ m ∈ V ∧
      ∃ (k : ℕ) (c : Fin k → Directions), ∀ q ∈ M ∩ V, Covers zeros b q k c at hactive
  classical
  have h (a : ↥(M \ U)) := hactive a.val a.property
  choose V ho ha k c hcov using h
  have hcover : M \ U ⊆ ⋃ a, V a := fun q hq => mem_iUnion.mpr ⟨⟨q,hq⟩,ha _⟩
  obtain ⟨I,hI⟩ := hc.elim_finite_subcover V ho hcover
  let L := Σ a : ↥I, Fin (k a.val)
  let n := Fintype.card L
  let e : L ≃ Fin n := Fintype.equivFin L
  let H := fun i : Fin n => c (e.symm i).1.val (e.symm i).2
  apply exclude_patches (zeros n H) M b hM (hzero n H) (hbase n H)
  intro m hm
  by_cases hb : m = b
  · subst m
    exact hbasewin n H
  by_cases hu : m ∈ U
  · exact hprotected m ⟨hm,hu⟩ hb n H
  obtain ⟨a,haI,hV⟩ := mem_iUnion₂.mp (hI ⟨hm,hu⟩)
  let σ := fun j : Fin (k a) => e ⟨⟨a,haI⟩,j⟩
  apply hcov a m ⟨hm,hV⟩ n H σ
  · intro i j hij
    exact eq_of_heq (Sigma.mk.inj (e.injective hij)).2
  · intro j
    exact congrArg (fun t : L => c t.1.val t.2) (e.symm_apply_apply (⟨⟨a,haI⟩,j⟩ : L))

private theorem checkedExpected :
  ∀ {Q : Type u} [TopologicalSpace Q] [T2Space Q] {Directions : Type v}
      (zeros : ∀ n : ℕ, (Fin n → Directions) → Q → Perturbation → Prop)
      (M U : Set Q) (b : Q),
    IsCompact M → IsCompact (M \ U) →
    (∀ n H q, zeros n H q 0 ↔ q ∈ M) →
    (∀ n H p, zeros n H b p) →
    let P := fun (Z : Q → Perturbation → Prop) (b a : Q) =>
      ∃ (O : Set (Q × Perturbation)) (G : Set Perturbation),
        IsOpen O ∧ (a,0) ∈ O ∧ IsGδ G ∧ Dense G ∧
        ∀ K : Set Perturbation, IsCompact K →
        ∃ T : Set (Q × Perturbation), IsCompact T ∧
          (∀ x ∈ T, x.2 ∈ K ∧ Z x.1 x.2) ∧
          (∀ q p, p ∈ K → (q,p) ∈ O → Z q p → (q,p) ∈ T) ∧
          ∀ p ∈ K, p ∈ G → ∀ N : Set Q,
            (∀ q ∈ N, Z q p) → (∀ q, (q,p) ∈ T → q ∈ N) →
            ∀ m : N, (m.val,p) ∈ O →
              (m.val = b → ∃ r : OpenPartialHomeomorph N NNReal, m ∈ r.source ∧ r m = 0) ∧
              (m.val ≠ b → ∃ c : OpenPartialHomeomorph N ℝ, m ∈ c.source);
    (∀ n H, P (zeros n H) b b) →
    (∀ m ∈ M ∩ U, m ≠ b → ∀ n H, P (zeros n H) b m) →
    (∀ m ∈ M \ U, ∃ V : Set Q, IsOpen V ∧ m ∈ V ∧
      ∃ (k : ℕ) (c : Fin k → Directions), ∀ q ∈ M ∩ V, ∀ (n : ℕ) (H : Fin n → Directions) (σ : Fin k → Fin n),
          Function.Injective σ → (∀ j, H (σ j) = c j) → P (zeros n H) b q) →
    False := finite_columns_and_patches.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalTwoFiniteCoversExcludeAnIsolatedBoundaryRay
