import KnotHolonomy.ProofExecution20261113.OriginalASDLongNeckHasItsActualNonlinearRecovery
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section

open Set Filter
open scoped _root_.Topology NNReal

set_option autoImplicit false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLongNeckGivesItsActualCollar

universe u v w z

def originalExtractionOpen {M : Type w} {P : Type z} [TopologicalSpace M]
    (V : P → ℕ → Set M) (U : Set (M ⊕ P)) : Prop :=
  IsOpen (Sum.inl ⁻¹' U) ∧
    ∀ p : P, Sum.inr p ∈ U → ∃ n : ℕ, V p n ⊆ Sum.inl ⁻¹' U

def originalCollarSource {M : Type w} {P : Type z}
    (γ : ℝ → M) (p : P) (T₀ : ℝ) : Set (M ⊕ P) :=
  {Sum.inr p} ∪ Sum.inl '' (γ '' Ioi T₀)

def originalCollarCoordinate (c T : ℝ) : ℝ≥0 :=
  ⟨Real.exp (-c * T), (Real.exp_pos _).le⟩

private theorem isOpenEmbedding_of_continuous_injective_isOpenMap
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {f : α → β}
    (hcont : Continuous f) (hinj : Function.Injective f) (hopen : IsOpenMap f) :
    Topology.IsOpenEmbedding f := by
  refine ⟨⟨⟨TopologicalSpace.ext_iff.mpr fun U => ?_⟩, hinj⟩, ?_⟩
  · rw [isOpen_induced_iff]
    constructor
    · intro hU
      exact ⟨f '' U, hopen U hU, Set.preimage_image_eq U hinj⟩
    · rintro ⟨W, hW, rfl⟩
      exact hW.preimage hcont
  · rw [← Set.image_univ]
    exact hopen Set.univ isOpen_univ

private theorem real_injOn_Icc_image_contains_open_interval
    {a T b : ℝ} {f : ℝ → ℝ} (haT : a < T) (hTb : T < b)
    (hcont : ContinuousOn f (Icc a b)) (hinj : InjOn f (Icc a b)) :
    f T ∈ Ioo (min (f a) (f b)) (max (f a) (f b)) ∧
      Ioo (min (f a) (f b)) (max (f a) (f b)) ⊆ f '' Icc a b := by
  have haIcc : a ∈ Icc a b := ⟨le_rfl, (haT.trans hTb).le⟩
  have hTIcc : T ∈ Icc a b := ⟨haT.le, hTb.le⟩
  have hbIcc : b ∈ Icc a b := ⟨(haT.trans hTb).le, le_rfl⟩
  have hfa_ne_fT : f a ≠ f T := fun h => ne_of_lt haT (hinj haIcc hTIcc h)
  have hfb_ne_fT : f b ≠ f T := fun h => ne_of_gt hTb (hinj hbIcc hTIcc h)
  have hfa_ne_fb : f a ≠ f b := fun h => ne_of_lt (haT.trans hTb) (hinj haIcc hbIcc h)
  have hSubL : Icc a T ⊆ Icc a b := Icc_subset_Icc_right hTb.le
  have hSubR : Icc T b ⊆ Icc a b := Icc_subset_Icc_left haT.le
  have hNotGt : ¬ (f a < f T ∧ f b < f T) := by
    rintro ⟨haLt, hbLt⟩
    rcases lt_or_gt_of_ne hfa_ne_fb with hab | hba
    · have hmem : f b ∈ f '' Icc a T :=
        intermediate_value_Icc haT.le (hcont.mono hSubL) ⟨hab.le, hbLt.le⟩
      obtain ⟨c, hc, hfc⟩ := hmem
      have hcb : c = b := hinj (hSubL hc) hbIcc hfc
      linarith [hc.2]
    · have hmem : f a ∈ f '' Icc T b :=
        intermediate_value_Icc' hTb.le (hcont.mono hSubR) ⟨hba.le, haLt.le⟩
      obtain ⟨c, hc, hfc⟩ := hmem
      have hca : c = a := hinj (hSubR hc) haIcc hfc
      linarith [hc.1]
  have hNotLt : ¬ (f T < f a ∧ f T < f b) := by
    rintro ⟨hTa, hTb'⟩
    rcases lt_or_gt_of_ne hfa_ne_fb with hab | hba
    · have hmem : f a ∈ f '' Icc T b :=
        intermediate_value_Icc hTb.le (hcont.mono hSubR) ⟨hTa.le, hab.le⟩
      obtain ⟨c, hc, hfc⟩ := hmem
      have hca : c = a := hinj (hSubR hc) haIcc hfc
      linarith [hc.1]
    · have hmem : f b ∈ f '' Icc a T :=
        intermediate_value_Icc' haT.le (hcont.mono hSubL) ⟨hTb'.le, hba.le⟩
      obtain ⟨c, hc, hfc⟩ := hmem
      have hcb : c = b := hinj (hSubL hc) hbIcc hfc
      linarith [hc.2]
  rcases lt_or_gt_of_ne hfa_ne_fT with haLt | hTa
  · have hTltb : f T < f b := by
      rcases lt_or_gt_of_ne hfb_ne_fT with hbLt | hTltb
      · exact False.elim (hNotGt ⟨haLt, hbLt⟩)
      · exact hTltb
    have hmin : min (f a) (f b) = f a := min_eq_left (haLt.trans hTltb).le
    have hmax : max (f a) (f b) = f b := max_eq_right (haLt.trans hTltb).le
    rw [hmin, hmax]
    refine ⟨⟨haLt, hTltb⟩, ?_⟩
    exact Ioo_subset_Icc_self.trans (intermediate_value_Icc (haT.trans hTb).le hcont)
  · have hbltT : f b < f T := by
      rcases lt_or_gt_of_ne hfb_ne_fT with hbLt | hTltb
      · exact hbLt
      · exact False.elim (hNotLt ⟨hTa, hTltb⟩)
    have hmin : min (f a) (f b) = f b := min_eq_right (hbltT.trans hTa).le
    have hmax : max (f a) (f b) = f a := max_eq_left (hbltT.trans hTa).le
    rw [hmin, hmax]
    refine ⟨⟨hbltT, hTa⟩, ?_⟩
    exact Ioo_subset_Icc_self.trans (intermediate_value_Icc' (haT.trans hTb).le hcont)

theorem the_same_finite_neck_orbits_have_their_actual_open_embedding :
∀ (M : Type w) [TopologicalSpace M] (T₀ : ℝ) (γ : ℝ → M),
    ContinuousOn γ (Ioi T₀) → InjOn γ (Ioi T₀) →
    (∀ T ∈ Ioi T₀, ∃ e : OpenPartialHomeomorph M ℝ, γ T ∈ e.source) →
    Topology.IsOpenEmbedding (fun T : Ioi T₀ => γ T.val) := by
  intro M _ T₀ γ hCont hInj hCharts
  let g : Ioi T₀ → M := fun T => γ T.val
  have hgCont : Continuous g := continuousOn_iff_continuous_domRestrict.mp hCont
  have hgInj : Function.Injective g := fun x y hxy =>
    Subtype.ext (hInj x.2 y.2 hxy)
  have hgOpen : IsOpenMap g := by
    intro U hU
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨x, hxU, rfl⟩
    let T : ℝ := x.val
    obtain ⟨e, hγTe⟩ := hCharts T x.2
    have hOpenPre : IsOpen (U ∩ g ⁻¹' e.source) :=
      hU.inter (e.open_source.preimage hgCont)
    let V : Set ℝ := Subtype.val '' (U ∩ g ⁻¹' e.source)
    have hVopen : IsOpen V := isOpen_Ioi.isOpenMap_subtype_val _ hOpenPre
    have hTV : T ∈ V := ⟨x, ⟨hxU, hγTe⟩, rfl⟩
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hVopen T hTV
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    let a : ℝ := T - δ
    let b : ℝ := T + δ
    have haT : a < T := by dsimp only [a]; linarith
    have hTb : T < b := by dsimp only [b]; linarith
    have hIccV : Icc a b ⊆ V := by
      intro t ht
      apply hBall
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp only [a, b, δ] at ht ⊢
      constructor <;> linarith [ht.1, ht.2]
    have hIccSub : Icc a b ⊆ Ioi T₀ := by
      intro t ht
      obtain ⟨s, _, rfl⟩ := hIccV ht
      exact s.2
    have hIccSource : MapsTo γ (Icc a b) e.source := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := hIccV ht
      exact hs.2
    let f : ℝ → ℝ := fun t => e (γ t)
    have hfCont : ContinuousOn f (Icc a b) :=
      e.continuousOn.comp (hCont.mono hIccSub) hIccSource
    have hfInj : InjOn f (Icc a b) := fun t₁ ht₁ t₂ ht₂ hfEq =>
      hInj (hIccSub ht₁) (hIccSub ht₂)
        (e.injOn (hIccSource ht₁) (hIccSource ht₂) hfEq)
    obtain ⟨hfTmem, hIooSub⟩ :=
      real_injOn_Icc_image_contains_open_interval haT hTb hfCont hfInj
    let I : Set ℝ := Ioo (min (f a) (f b)) (max (f a) (f b))
    let W : Set M := e.source ∩ e ⁻¹' I
    have hWopen : IsOpen W := by
      rw [isOpen_iff_mem_nhds]
      intro m hm
      have heContAt : ContinuousAt e m := e.continuousAt hm.1
      exact Filter.inter_mem (e.open_source.mem_nhds hm.1)
        (heContAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hm.2))
    refine ⟨W, ?_, hWopen, ⟨hγTe, hfTmem⟩⟩
    intro m hm
    obtain ⟨t, htIcc, hft⟩ := hIooSub hm.2
    have hγt_eq_m : γ t = m := e.injOn (hIccSource htIcc) hm.1 hft
    obtain ⟨s, hs, hst⟩ := hIccV htIcc
    refine ⟨s, hs.1, ?_⟩
    dsimp only [g]
    rw [hst, hγt_eq_m]
  exact isOpenEmbedding_of_continuous_injective_isOpenMap hgCont hgInj hgOpen

theorem the_same_actual_energy_marker_forces_the_neck_length_to_escape :
∀ (M : Type w) (J : M → ℝ → ℝ) (j₀ : ℝ) (x : M),
    StrictAnti (J x) →
    ∀ (T R : ℝ), J x (2 * T) = j₀ → j₀ < J x (2 * R) → R < T := by
  intro M J j₀ x hAnti T R hT hR
  by_contra hNot
  have hTR : T ≤ R := not_lt.mp hNot
  have h2TR : 2 * T ≤ 2 * R := by linarith
  have hJle : J x (2 * R) ≤ J x (2 * T) := hAnti.antitone h2TR
  linarith

theorem the_actual_extraction_windows_supply_the_same_original_open_collar :
∀ (M : Type w) (P : Type z) [TopologicalSpace M] [T2Space M]
    (V : P → ℕ → Set M) (T₀ : P → ℝ) (γ : P → ℝ → M) (c : ℝ),
    0 < c →
    (∀ p n, IsOpen (V p n)) →
    (∀ p i j, ∃ k, V p k ⊆ V p i ∩ V p j) →
    (∀ p, Topology.IsOpenEmbedding (fun T : Ioi (T₀ p) => γ p T.val)) →
    (∀ p n, ∃ T > T₀ p, ∀ t > T, γ p t ∈ V p n) →
    (∀ p, ∀ T > T₀ p, ∃ n, V p n ⊆ γ p '' Ioi T) →
    (∀ (x : M) (p : P), ∃ (U : Set M) (n : ℕ), IsOpen U ∧ x ∈ U ∧ Disjoint U (V p n)) →
    (∀ p q : P, p ≠ q → ∃ i j : ℕ, Disjoint (V p i) (V q j)) →
    ∃ t : TopologicalSpace (M ⊕ P),
      letI : TopologicalSpace (M ⊕ P) := t
      (∀ U : Set (M ⊕ P), IsOpen U ↔ originalExtractionOpen V U) ∧
      T2Space (M ⊕ P) ∧
      Topology.IsOpenEmbedding (Sum.inl : M → M ⊕ P) ∧
      (∀ p : P, ∃ e : OpenPartialHomeomorph (M ⊕ P) ℝ≥0,
        e.source = originalCollarSource (γ p) p (T₀ p) ∧
        e.target = Iio (originalCollarCoordinate c (T₀ p)) ∧ e (Sum.inr p) = 0 ∧
        ∀ T > T₀ p, e (Sum.inl (γ p T)) = originalCollarCoordinate c T) := by
  intro M P _ _ V T₀ γ c hc hVopen hVinter hγEmb hCofinal1 hCofinal2 hSepMP hSepPP
  let t : TopologicalSpace (M ⊕ P) := {
    IsOpen := originalExtractionOpen V
    isOpen_univ := ⟨by simp [isOpen_univ], fun p _ => ⟨0, by simp⟩⟩
    isOpen_inter := fun s u hs hu => by
      refine ⟨?_, ?_⟩
      · rw [Set.preimage_inter]
        exact hs.1.inter hu.1
      · intro p hp
        obtain ⟨i, hi⟩ := hs.2 p hp.1
        obtain ⟨j, hj⟩ := hu.2 p hp.2
        obtain ⟨k, hk⟩ := hVinter p i j
        refine ⟨k, ?_⟩
        rw [Set.preimage_inter]
        exact hk.trans (Set.inter_subset_inter hi hj)
    isOpen_sUnion := fun S hS => by
      refine ⟨?_, ?_⟩
      · rw [Set.preimage_sUnion]
        exact isOpen_biUnion fun u hu => (hS u hu).1
      · intro p hp
        obtain ⟨u, huS, hpu⟩ := Set.mem_sUnion.mp hp
        obtain ⟨n, hn⟩ := (hS u huS).2 p hpu
        exact ⟨n, hn.trans (Set.preimage_mono (Set.subset_sUnion_of_mem huS))⟩
  }
  let : TopologicalSpace (M ⊕ P) := t
  have hOpenIff : ∀ U : Set (M ⊕ P), IsOpen U ↔ originalExtractionOpen V U := fun _ => Iff.rfl
  have hInlOpen : ∀ W : Set M, IsOpen W → IsOpen (Sum.inl '' W : Set (M ⊕ P)) := by
    intro W hW
    rw [hOpenIff]
    refine ⟨?_, ?_⟩
    · rwa [Set.preimage_image_eq W Sum.inl_injective]
    · rintro p ⟨m, _, hm⟩
      cases hm
  let Wnbhd : P → ℕ → Set (M ⊕ P) := fun p n => {Sum.inr p} ∪ Sum.inl '' V p n
  have hWnbhdPre : ∀ p n, Sum.inl ⁻¹' Wnbhd p n = V p n := by
    intro p n
    ext m
    simp [Wnbhd]
  have hWnbhdOpen : ∀ p n, IsOpen (Wnbhd p n) := by
    intro p n
    rw [hOpenIff]
    refine ⟨?_, ?_⟩
    · rw [hWnbhdPre]
      exact hVopen p n
    · intro q hq
      rcases hq with hEq | ⟨m, _, hm⟩
      · have hqp : q = p := Sum.inr.inj hEq
        subst hqp
        exact ⟨n, by rw [hWnbhdPre]⟩
      · cases hm
  have hT2 : T2Space (M ⊕ P) := by
    refine ⟨fun x y hxy => ?_⟩
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have hab : a ≠ b := fun h => hxy (congrArg Sum.inl h)
        obtain ⟨u, v, hu, hv, ha, hb, hdisj⟩ := t2_separation hab
        refine ⟨Sum.inl '' u, Sum.inl '' v, hInlOpen u hu, hInlOpen v hv,
          ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, hmEq⟩
        cases Sum.inl.inj hmEq
        exact Set.disjoint_left.mp hdisj hm₁ hm₂
      | inr p =>
        obtain ⟨U, n, hUopen, haU, hdisj⟩ := hSepMP a p
        refine ⟨Sum.inl '' U, Wnbhd p n, hInlOpen U hUopen, hWnbhdOpen p n,
          ⟨a, haU, rfl⟩, Or.inl rfl, ?_⟩
        rw [Set.disjoint_left]
        rintro _ ⟨m, hmU, rfl⟩ hmW
        rcases hmW with hEq | ⟨m', hm'V, hmEq⟩
        · cases hEq
        · cases Sum.inl.inj hmEq
          exact Set.disjoint_left.mp hdisj hmU hm'V
    | inr p =>
      cases y with
      | inl b =>
        obtain ⟨U, n, hUopen, hbU, hdisj⟩ := hSepMP b p
        refine ⟨Wnbhd p n, Sum.inl '' U, hWnbhdOpen p n, hInlOpen U hUopen,
          Or.inl rfl, ⟨b, hbU, rfl⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro _ hmW ⟨m, hmU, rfl⟩
        rcases hmW with hEq | ⟨m', hm'V, hmEq⟩
        · cases hEq
        · cases Sum.inl.inj hmEq
          exact Set.disjoint_left.mp hdisj hmU hm'V
      | inr q =>
        have hpq : p ≠ q := fun h => hxy (congrArg Sum.inr h)
        obtain ⟨i, j, hdisj⟩ := hSepPP p q hpq
        refine ⟨Wnbhd p i, Wnbhd q j, hWnbhdOpen p i, hWnbhdOpen q j,
          Or.inl rfl, Or.inl rfl, ?_⟩
        rw [Set.disjoint_left]
        intro z hzp hzq
        rcases hzp with rfl | ⟨m, hmV, rfl⟩
        · rcases hzq with hEq | ⟨m, _, hm⟩
          · exact hpq (Sum.inr.inj hEq)
          · cases hm
        · rcases hzq with hEq | ⟨m', hm'V, hmEq⟩
          · cases hEq
          · cases Sum.inl.inj hmEq
            exact Set.disjoint_left.mp hdisj hmV hm'V
  have hInlCont : Continuous (Sum.inl : M → M ⊕ P) :=
    continuous_def.mpr fun _ hU => hU.1
  have hInlEmb : Topology.IsOpenEmbedding (Sum.inl : M → M ⊕ P) :=
    isOpenEmbedding_of_continuous_injective_isOpenMap hInlCont Sum.inl_injective hInlOpen
  have hCollar :
      ∀ p : P, ∃ e : OpenPartialHomeomorph (M ⊕ P) ℝ≥0,
        e.source = originalCollarSource (γ p) p (T₀ p) ∧
        e.target = Iio (originalCollarCoordinate c (T₀ p)) ∧ e (Sum.inr p) = 0 ∧
        ∀ T > T₀ p, e (Sum.inl (γ p T)) = originalCollarCoordinate c T := by
    intro p
    let g : Ioi (T₀ p) → M := fun T => γ p T.val
    have hgEmb : Topology.IsOpenEmbedding g := hγEmb p
    have hgInj : Function.Injective g := hgEmb.injective
    have hgCont : Continuous g := hgEmb.continuous
    have hγContOn : ContinuousOn (γ p) (Ioi (T₀ p)) :=
      continuousOn_iff_continuous_domRestrict.mpr hgCont
    have hCoordPos : ∀ T : ℝ, (0 : ℝ≥0) < originalCollarCoordinate c T := fun T => by
      change (0 : ℝ) < Real.exp (-c * T)
      exact Real.exp_pos _
    have hCoordAnti : StrictAnti (originalCollarCoordinate c) := by
      intro T₁ T₂ hlt
      change Real.exp (-c * T₂) < Real.exp (-c * T₁)
      exact Real.exp_lt_exp.mpr (by nlinarith)
    have hCoordCont : Continuous (originalCollarCoordinate c) :=
      Continuous.subtype_mk
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)) _
    let Tof : ℝ≥0 → ℝ := fun y => -(Real.log (y : ℝ)) / c
    have hTof_coord : ∀ T : ℝ, Tof (originalCollarCoordinate c T) = T := fun T => by
      change -(Real.log (Real.exp (-c * T))) / c = T
      rw [Real.log_exp]
      field_simp [ne_of_gt hc]
    have hTof_gt : ∀ {T : ℝ} {y : ℝ≥0},
        (0 : ℝ≥0) < y → y < originalCollarCoordinate c T → T < Tof y := by
      intro T y hy0 hyLt
      have hy0' : (0 : ℝ) < (y : ℝ) := hy0
      have hyLt' : (y : ℝ) < Real.exp (-c * T) := hyLt
      have hlog : Real.log (y : ℝ) < -c * T := by
        have h := Real.log_lt_log hy0' hyLt'
        rwa [Real.log_exp] at h
      dsimp only [Tof]
      rw [lt_div_iff₀ hc]
      linarith
    have hCoord_Tof : ∀ {y : ℝ≥0}, (0 : ℝ≥0) < y → originalCollarCoordinate c (Tof y) = y := by
      intro y hy0
      apply Subtype.ext
      change Real.exp (-c * (-(Real.log (y : ℝ)) / c)) = (y : ℝ)
      have harg : -c * (-(Real.log (y : ℝ)) / c) = Real.log (y : ℝ) := by
        field_simp [ne_of_gt hc]
      rw [harg, Real.exp_log (show (0 : ℝ) < (y : ℝ) from hy0)]
    classical
    let toFun : M ⊕ P → ℝ≥0 := fun z =>
      match z with
      | Sum.inr _ => 0
      | Sum.inl m =>
        if h : ∃ T : Ioi (T₀ p), γ p T.val = m
        then originalCollarCoordinate c (Classical.choose h).val
        else 0
    let invFun : ℝ≥0 → M ⊕ P := fun y =>
      if y = 0 then Sum.inr p else Sum.inl (γ p (Tof y))
    have hToFun_val : ∀ T > T₀ p, toFun (Sum.inl (γ p T)) = originalCollarCoordinate c T := by
      intro T hT
      have hex : ∃ T' : Ioi (T₀ p), γ p T'.val = γ p T := ⟨⟨T, hT⟩, rfl⟩
      dsimp only [toFun]
      simp only [hex, ↓reduceDIte]
      have hspec : g (Classical.choose hex) = g ⟨T, hT⟩ := Classical.choose_spec hex
      have heq : Classical.choose hex = ⟨T, hT⟩ := hgInj hspec
      rw [heq]
    have hOpenRangeG : IsOpen (γ p '' Ioi (T₀ p)) := by
      have hEq : γ p '' Ioi (T₀ p) = Set.range g := by
        ext m
        simp [g]
      rw [hEq]
      exact hgEmb.isOpen_range
    have hOpenSource : IsOpen (originalCollarSource (γ p) p (T₀ p)) := by
      rw [hOpenIff]
      have hPre : Sum.inl ⁻¹' originalCollarSource (γ p) p (T₀ p) = γ p '' Ioi (T₀ p) := by
        ext m
        simp [originalCollarSource]
      refine ⟨by rw [hPre]; exact hOpenRangeG, ?_⟩
      intro q hq
      rcases hq with hEq | ⟨m, _, hm⟩
      · have hqp : q = p := Sum.inr.inj hEq
        rw [hqp]
        obtain ⟨n, hn⟩ := hCofinal2 p (T₀ p + 1) (by linarith)
        refine ⟨n, ?_⟩
        rw [hPre]
        exact hn.trans (Set.image_mono (Set.Ioi_subset_Ioi (by linarith)))
      · cases hm
    have hMapSource : ∀ ⦃x : M ⊕ P⦄,
        x ∈ originalCollarSource (γ p) p (T₀ p) →
          toFun x ∈ Iio (originalCollarCoordinate c (T₀ p)) := by
      intro x hx
      rcases hx with rfl | ⟨m, ⟨T, hT, rfl⟩, rfl⟩
      · exact hCoordPos (T₀ p)
      · rw [hToFun_val T hT]
        exact hCoordAnti hT
    have hMapTarget : ∀ ⦃y : ℝ≥0⦄,
        y ∈ Iio (originalCollarCoordinate c (T₀ p)) →
          invFun y ∈ originalCollarSource (γ p) p (T₀ p) := by
      intro y hy
      by_cases hy0 : y = 0
      · dsimp only [invFun]
        simp only [hy0, ↓reduceIte]
        exact Or.inl rfl
      · have hypos : (0 : ℝ≥0) < y := pos_iff_ne_zero.mpr hy0
        have hTgt : T₀ p < Tof y := hTof_gt hypos hy
        dsimp only [invFun]
        simp only [hy0, ↓reduceIte]
        exact Or.inr ⟨γ p (Tof y), ⟨Tof y, hTgt, rfl⟩, rfl⟩
    have hLeftInv : ∀ ⦃x : M ⊕ P⦄,
        x ∈ originalCollarSource (γ p) p (T₀ p) → invFun (toFun x) = x := by
      intro x hx
      rcases hx with rfl | ⟨m, ⟨T, hT, rfl⟩, rfl⟩
      · simp [toFun, invFun]
      · rw [hToFun_val T hT]
        have hne : originalCollarCoordinate c T ≠ 0 := ne_of_gt (hCoordPos T)
        dsimp only [invFun]
        simp only [hne, ↓reduceIte, hTof_coord T]
    have hRightInv : ∀ ⦃y : ℝ≥0⦄,
        y ∈ Iio (originalCollarCoordinate c (T₀ p)) → toFun (invFun y) = y := by
      intro y hy
      by_cases hy0 : y = 0
      · subst hy0
        simp [toFun, invFun]
      · have hypos : (0 : ℝ≥0) < y := pos_iff_ne_zero.mpr hy0
        have hTgt : T₀ p < Tof y := hTof_gt hypos hy
        dsimp only [invFun]
        simp only [hy0, ↓reduceIte, hToFun_val (Tof y) hTgt, hCoord_Tof hypos]
    have hContToFun : ContinuousOn toFun (originalCollarSource (γ p) p (T₀ p)) := by
      intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      rcases hx with rfl | ⟨m, ⟨T, hT, rfl⟩, rfl⟩
      · change Tendsto toFun (𝓝 (Sum.inr p)) (𝓝 (0 : ℝ≥0))
        rw [Metric.tendsto_nhds]
        intro ε hε
        let T₁ : ℝ := max (T₀ p + 1) (-(Real.log (ε / 2)) / c + 1)
        have hT₁gt : T₀ p < T₁ := by
          have : T₀ p + 1 ≤ T₁ := le_max_left _ _
          linarith
        have hT₁log : -(Real.log (ε / 2)) / c < T₁ := by
          have : -(Real.log (ε / 2)) / c + 1 ≤ T₁ := le_max_right _ _
          linarith
        have hExpT₁ : Real.exp (-c * T₁) < ε / 2 := by
          have h1 : -c * T₁ < Real.log (ε / 2) := by
            have hmul := (div_lt_iff₀ hc).mp hT₁log
            linarith
          have h2 := Real.exp_lt_exp.mpr h1
          rwa [Real.exp_log (half_pos hε)] at h2
        obtain ⟨n, hn⟩ := hCofinal2 p T₁ hT₁gt
        refine Filter.mem_of_superset ((hWnbhdOpen p n).mem_nhds (Or.inl rfl)) ?_
        intro z hz
        rcases hz with rfl | ⟨m', hm'V, rfl⟩
        · simpa [toFun] using hε
        · obtain ⟨t', ht'gt, rfl⟩ := hn hm'V
          have ht'0 : T₀ p < t' := hT₁gt.trans ht'gt
          change dist (toFun (Sum.inl (γ p t'))) 0 < ε
          rw [hToFun_val t' ht'0]
          change dist (Real.exp (-c * t')) 0 < ε
          rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)]
          have hT₁lt : T₁ < t' := ht'gt
          have hExpLt : Real.exp (-c * t') < Real.exp (-c * T₁) :=
            Real.exp_lt_exp.mpr (by nlinarith)
          linarith
      · let φ : Ioi (T₀ p) → M ⊕ P := Sum.inl ∘ g
        have hφEmb : Topology.IsOpenEmbedding φ := hInlEmb.comp hgEmb
        have hComp : toFun ∘ φ = fun s : Ioi (T₀ p) => originalCollarCoordinate c s.val := by
          funext s
          exact hToFun_val s.val s.2
        have hCompCont : Continuous (toFun ∘ φ) := by
          rw [hComp]
          exact hCoordCont.comp continuous_subtype_val
        rw [ContinuousAt, tendsto_nhds]
        intro O hO hOm
        let s₀ : Ioi (T₀ p) := ⟨T, hT⟩
        have hs₀ : s₀ ∈ (toFun ∘ φ) ⁻¹' O := hOm
        have hU₀open : IsOpen ((toFun ∘ φ) ⁻¹' O) := hO.preimage hCompCont
        refine Filter.mem_of_superset
          ((hφEmb.isOpenMap _ hU₀open).mem_nhds ⟨s₀, hs₀, rfl⟩) ?_
        rintro _ ⟨s, hs, rfl⟩
        exact hs
    have hContInvFun : ContinuousOn invFun (Iio (originalCollarCoordinate c (T₀ p))) := by
      intro y hy
      refine ContinuousAt.continuousWithinAt ?_
      by_cases hy0 : y = 0
      · subst hy0
        rw [ContinuousAt, tendsto_nhds]
        intro U hU hUp
        have hpU : Sum.inr p ∈ U := by simpa [invFun] using hUp
        obtain ⟨n, hn⟩ := hU.2 p hpU
        obtain ⟨T₁, _hT₁gt, hTail⟩ := hCofinal1 p n
        refine Filter.mem_of_superset (isOpen_Iio.mem_nhds (hCoordPos T₁)) ?_
        intro y' hy'
        by_cases hy'0 : y' = 0
        · subst hy'0
          simpa [invFun] using hpU
        · have hy'pos : (0 : ℝ≥0) < y' := pos_iff_ne_zero.mpr hy'0
          have hTgt : T₁ < Tof y' := hTof_gt hy'pos hy'
          have hγInV : γ p (Tof y') ∈ V p n := hTail (Tof y') hTgt
          simp only [Set.mem_preimage, invFun, hy'0, ↓reduceIte]
          exact hn hγInV
      · have hypos : (0 : ℝ≥0) < y := pos_iff_ne_zero.mpr hy0
        have hTgt : T₀ p < Tof y := hTof_gt hypos hy
        have hTofContAt : ContinuousAt Tof y := by
          have hlog : ContinuousAt (fun r : ℝ => Real.log r) (y : ℝ) :=
            Real.continuousAt_log (ne_of_gt (show (0 : ℝ) < (y : ℝ) from hypos))
          have h1 : ContinuousAt (fun y' : ℝ≥0 => Real.log (y' : ℝ)) y :=
            hlog.comp NNReal.continuous_coe.continuousAt
          exact h1.neg.div_const c
        have hγContAt : ContinuousAt (γ p) (Tof y) :=
          hγContOn.continuousAt (isOpen_Ioi.mem_nhds hTgt)
        have hAuxContAt : ContinuousAt (fun y' : ℝ≥0 => Sum.inl (γ p (Tof y')) : ℝ≥0 → M ⊕ P) y :=
          hInlCont.continuousAt.comp (hγContAt.comp hTofContAt)
        refine hAuxContAt.congr ?_
        filter_upwards [isOpen_Ioi.mem_nhds hypos] with y' hy'
        have hy'ne : y' ≠ 0 := ne_of_gt hy'
        simp only [invFun, hy'ne, ↓reduceIte]
    refine ⟨{
      toFun := toFun
      invFun := invFun
      source := originalCollarSource (γ p) p (T₀ p)
      target := Iio (originalCollarCoordinate c (T₀ p))
      map_source' := hMapSource
      map_target' := hMapTarget
      left_inv' := hLeftInv
      right_inv' := hRightInv
      open_source := hOpenSource
      open_target := isOpen_Iio
      continuousOn_toFun := hContToFun
      continuousOn_invFun := hContInvFun
    }, rfl, rfl, rfl, hToFun_val⟩
  exact ⟨t, hOpenIff, hT2, hInlEmb, hCollar⟩

theorem the_same_neck_zero_family_has_its_actual_marked_orbit_curve :
∀ (X : Type u) (Y : Type v) (M₀ : Type w) [TopologicalSpace M₀] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    ∀ (H : ℝ → X → Y × ℝ) (A : ℝ → X →L[ℝ] Y × ℝ) (J : ℝ → (Y × ℝ) →L[ℝ] X)
      (e : ℝ → Y) (M B r₀ r T₀ : ℝ),
      0 ≤ M → 0 ≤ B → 0 < r → r < r₀ → 2 * M * B * r ≤ (1 / 2 : ℝ) →
      let U := Set.Ioi T₀
      let N := fun T x => H T x - (e T, 0) - A T x
      let Φ := fun T => GluingQuantitativeNonlinearGeneric.correctionMap (e T, 0) (J T) (N T)
      (∀ T ∈ U, H T 0 = (e T, 0) ∧ ‖J T‖ ≤ M ∧ M * ‖e T‖ ≤ r / 2 ∧
        (∀ z, A T (J T z) = z) ∧ (∀ x, J T (A T x) = x)) →
      (∀ T ∈ U, ∀ a ∈ Metric.closedBall (0 : X) r₀,
        ∀ b ∈ Metric.closedBall (0 : X) r₀,
          ‖N T a - N T b‖ ≤ B * (‖a‖ + ‖b‖) * ‖a - b‖) →
      (∀ a ∈ Metric.closedBall (0 : X) r, ContinuousOn (fun T => Φ T a) U) →
      ∀ (toOrbit : ℝ × X → M₀) (Jenergy : M₀ → ℝ → ℝ) (j₀ : ℝ),
        ContinuousOn toOrbit (U ×ˢ Metric.closedBall (0 : X) r) →
        (∀ (T : ℝ) (a : X), T ∈ U → a ∈ Metric.closedBall (0 : X) r → H T a = 0 →
          Jenergy (toOrbit (T, a)) (2 * T) = j₀) →
        (∀ (x : M₀) (a b : ℝ), Jenergy x a = j₀ → Jenergy x b = j₀ → a = b) →
      ∃ x : ℝ → X, ContinuousOn x U ∧
        ContinuousOn (fun T => toOrbit (T, x T)) U ∧
        InjOn (fun T => toOrbit (T, x T)) U ∧
        (∀ T ∈ U, Jenergy (toOrbit (T, x T)) (2 * T) = j₀) ∧
        (∀ T ∈ U, x T ∈ Metric.closedBall (0 : X) r ∧ H T (x T) = 0 ∧
          ‖x T‖ ≤ 2 * M * ‖e T‖ ∧
          (∀ a ∈ Metric.closedBall (0 : X) r, H T a = 0 → a = x T)) ∧
        ∀ T ∈ U, ∀ T' ∈ U,
          ‖x T - x T'‖ ≤ 2 * ‖Φ T (x T') - Φ T' (x T')‖ := by
  intro X Y M₀ _ _ _ _ _ _ _ H A J e M B r₀ r T₀
    hM hB hr hrr0 hslope U N Φ hLin hN hContΦ toOrbit Jenergy j₀ hContOrbit hMark hMarkUnique
  obtain ⟨x, hxCont, hxProps, hxComp⟩ :=
    OriginalASDLongNeckHasItsActualNonlinearRecovery.the_same_original_phase_fixed_zeros_are_continuous_in_fixed_coordinates
      X Y H A J e M B r₀ r T₀ hM hB hr hrr0 hslope hLin hN hContΦ
  have hContCurve : ContinuousOn (fun T => toOrbit (T, x T)) U :=
    hContOrbit.comp (continuousOn_id.prodMk hxCont) fun T hT => ⟨hT, (hxProps T hT).1⟩
  have hMarkerCurve : ∀ T ∈ U, Jenergy (toOrbit (T, x T)) (2 * T) = j₀ := fun T hT =>
    hMark T (x T) hT (hxProps T hT).1 (hxProps T hT).2.1
  have hInjCurve : InjOn (fun T => toOrbit (T, x T)) U := by
    intro T₁ hT₁ T₂ hT₂ hEq
    have h1 : Jenergy (toOrbit (T₁, x T₁)) (2 * T₁) = j₀ := hMarkerCurve T₁ hT₁
    have h2 : Jenergy (toOrbit (T₁, x T₁)) (2 * T₂) = j₀ := by
      dsimp only at hEq
      rw [hEq]
      exact hMarkerCurve T₂ hT₂
    have h2eq : 2 * T₁ = 2 * T₂ := hMarkUnique (toOrbit (T₁, x T₁)) (2 * T₁) (2 * T₂) h1 h2
    linarith
  exact ⟨x, hxCont, hContCurve, hInjCurve, hMarkerCurve, hxProps, hxComp⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDLongNeckGivesItsActualCollar
