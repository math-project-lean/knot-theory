import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenOrdinaryBodyShowsItsNativeCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedRegularEndHasTheSameFullReadAndOrderedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDActualPeriodicBodyHighGraphHasBothCompactCutoffCommutators

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualOrdinaryBodyUnitaryDensity

universe u v

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

open private l2_energy measurable_chart_piecewise from
  KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedRegularEndHasTheSameFullReadAndOrderedWeakJets

private abbrev V4 := Model 4
private abbrev Axis := Fin 4
private abbrev axis (i : Axis) : V4 := EuclideanSpace.single i 1
private abbrev directional {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Axis) (f : V4 → F) (x : V4) : F := fderiv ℝ f x (axis i)

private theorem inverse_pullback_isometry {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (m : Measure X) (n : Measure Y)
    (Q : X → Y) (R : Y → X) (hQ : MeasurePreserving Q m n) (hRm : Measurable R)
    (hRQ : ∀ᵐ x ∂m, R (Q x) = x) (hQR : ∀ᵐ y ∂n, Q (R y) = y) :
    ∃ U : Lp F 2 n ≃ₗᵢ[ℝ] Lp F 2 m,
      ∀ z : Lp F 2 n, (fun x => U z x) =ᵐ[m] fun x => z (Q x) := by
  have hR : MeasurePreserving R n m := by
    refine ⟨hRm, ?_⟩
    have heq : R ∘ Q =ᵐ[m] id := hRQ
    rw [← hQ.map_eq, Measure.map_map hRm hQ.measurable, Measure.map_congr heq, Measure.map_id]
  let forward : Lp F 2 n →ₗᵢ[ℝ] Lp F 2 m := Lp.compMeasurePreservingₗᵢ ℝ Q hQ
  let backward : Lp F 2 m →ₗᵢ[ℝ] Lp F 2 n := Lp.compMeasurePreservingₗᵢ ℝ R hR
  have hf (z : Lp F 2 n) : (fun x => forward z x) =ᵐ[m] fun x => z (Q x) :=
    Lp.coeFn_compMeasurePreserving z hQ
  have hg (z : Lp F 2 m) : (fun y => backward z y) =ᵐ[n] fun y => z (R y) :=
    Lp.coeFn_compMeasurePreserving z hR
  have hleft (z : Lp F 2 n) : backward (forward z) = z := by
    apply Lp.ext
    filter_upwards [hg (forward z), hR.quasiMeasurePreserving.ae (hf z), hQR] with y hy hxy hy'
    exact hy.trans (hxy.trans (congrArg (fun q => z q) hy'))
  have hright (z : Lp F 2 m) : forward (backward z) = z := by
    apply Lp.ext
    filter_upwards [hf (backward z), hQ.quasiMeasurePreserving.ae (hg z), hRQ] with x hx hyx hx'
    exact hx.trans (hyx.trans (congrArg (fun q => z q) hx'))
  let U : Lp F 2 n ≃ₗᵢ[ℝ] Lp F 2 m :=
    { toLinearEquiv :=
        { toLinearMap := forward.toLinearMap
          invFun := backward
          left_inv := hleft
          right_inv := hright }
      norm_map' := forward.norm_map }
  exact ⟨U, hf⟩

/-- Multiplication by the positive square root identifies the exact two L² energies. -/
private theorem sqrt_density_isometry {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (m : Measure X)
    (ρ : X → ℝ) (hm : AEMeasurable ρ m) (hpos : ∀ᵐ x ∂m, 0 < ρ x) :
    let phys := m.withDensity (fun x => ENNReal.ofReal (ρ x))
    ∃ U : Lp F 2 phys ≃ₗᵢ[ℝ] Lp F 2 m,
      ∀ z : Lp F 2 phys, (fun x => U z x) =ᵐ[m] fun x => Real.sqrt (ρ x) • z x := by
  intro phys
  let s := fun x => Real.sqrt (ρ x)
  let κ := fun x => Real.toNNReal (ρ x)
  have hκ : AEMeasurable κ m := hm.real_toNNReal
  have hd : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) m := hm.ennreal_ofReal
  have hAC : phys ≪ m := withDensity_absolutelyContinuous _ _
  have hCA : m ≪ phys :=
    withDensity_absolutelyContinuous' hd (hpos.mono fun _ hx => (ENNReal.ofReal_pos.mpr hx).ne')
  have hs : AEMeasurable s m := Real.continuous_sqrt.measurable.comp_aemeasurable hm
  have hsfin (f : X → F) :
      (fun x => ‖s x • f x‖ ^ 2) =ᵐ[m] fun x => κ x • ‖f x‖ ^ 2 := by
    filter_upwards [hpos] with x hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hx.le]
    change ρ x * ‖f x‖ ^ 2 = (Real.toNNReal (ρ x) : ℝ) * ‖f x‖ ^ 2
    rw [Real.coe_toNNReal _ hx.le]
  have hmem (f : X → F) (hf : AEStronglyMeasurable f phys) :
      MemLp f 2 phys ↔ MemLp (fun x => s x • f x) 2 m := by
    have ha : AEStronglyMeasurable (fun x => s x • f x) m :=
      hs.aestronglyMeasurable.smul (hf.mono_ac hCA)
    rw [memLp_two_iff_integrable_sq_norm hf, memLp_two_iff_integrable_sq_norm ha]
    change Integrable (fun x => ‖f x‖ ^ 2) (m.withDensity (fun x => (κ x : ℝ≥0∞))) ↔ _
    rw [integrable_withDensity_iff_integrable_smul₀ hκ]
    exact integrable_congr (hsfin f).symm
  let forwardMem (z : Lp F 2 phys) := (hmem _ (Lp.aestronglyMeasurable z)).mp (Lp.memLp z)
  let forward (z : Lp F 2 phys) : Lp F 2 m := (forwardMem z).toLp _
  have hf (z : Lp F 2 phys) : (fun x => forward z x) =ᵐ[m] fun x => s x • z x :=
    (forwardMem z).coeFn_toLp
  let inverseFun (z : Lp F 2 m) := fun x => (s x)⁻¹ • z x
  have hmul (x : X) (hx : 0 < ρ x) (y : F) : s x • ((s x)⁻¹ • y) = y := by
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hx).ne', one_smul]
  have hinv (x : X) (hx : 0 < ρ x) (y : F) : (s x)⁻¹ • (s x • y) = y := by
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 hx).ne', one_smul]
  have backwardMem (z : Lp F 2 m) : MemLp (inverseFun z) 2 phys := by
    apply (hmem _ ((hs.inv.aestronglyMeasurable.smul (Lp.aestronglyMeasurable z)).mono_ac hAC)).mpr
    apply MemLp.ae_eq _ (Lp.memLp z)
    filter_upwards [hpos] with x hx
    exact (hmul x hx (z x)).symm
  let backward (z : Lp F 2 m) : Lp F 2 phys := (backwardMem z).toLp _
  have hg (z : Lp F 2 m) : (fun x => backward z x) =ᵐ[phys] inverseFun z :=
    (backwardMem z).coeFn_toLp
  have hnorm (z : Lp F 2 phys) : ‖forward z‖ = ‖z‖ := by
    have he : ‖forward z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [l2_energy (forward z), l2_energy z]
      calc
        _ = ∫ x, ‖s x • z x‖ ^ 2 ∂m := integral_congr_ae ((hf z).mono fun _ h => congrArg (fun y : F => ‖y‖ ^ 2) h)
        _ = ∫ x, κ x • ‖z x‖ ^ 2 ∂m := integral_congr_ae (hsfin z)
        _ = _ := (integral_withDensity_eq_integral_smul₀ hκ (fun x => ‖z x‖ ^ 2)).symm
    nlinarith [norm_nonneg (forward z), norm_nonneg z]
  let U : Lp F 2 phys ≃ₗᵢ[ℝ] Lp F 2 m :=
    { toLinearEquiv :=
        { toFun := forward
          invFun := backward
          left_inv := by
            intro z
            apply Lp.ext
            filter_upwards [hg (forward z), hAC.ae_le (hf z), hAC.ae_le hpos] with x hx hy hp
            rw [hx]
            change (s x)⁻¹ • forward z x = z x
            rw [hy, hinv x hp]
          right_inv := by
            intro z
            apply Lp.ext
            filter_upwards [hf (backward z), hCA.ae_le (hg z), hpos] with x hx hy hp
            rw [hx, hy]
            exact hmul x hp (z x)
          map_add' := by
            intro z w
            apply Lp.ext
            filter_upwards [hf (z+w), hf z, hf w, hCA.ae_le (Lp.coeFn_add z w),
              Lp.coeFn_add (forward z) (forward w)] with x hzw hz hw hs' ht
            change forward (z+w) x = (forward z + forward w) x
            rw [hzw, ht]
            change s x • (z+w) x = forward z x + forward w x
            rw [show (z+w) x = z x + w x from hs', smul_add, hz, hw]
          map_smul' := by
            intro r z
            apply Lp.ext
            filter_upwards [hf (r • z), hf z, hCA.ae_le (Lp.coeFn_smul r z),
              Lp.coeFn_smul r (forward z)] with x hrz hz hu ht
            change forward (r • z) x = (r • forward z) x
            rw [hrz, ht]
            change s x • (r • z) x = r • forward z x
            rw [show (r • z) x = r • z x from hu, hz, smul_comm] }
      norm_map' := hnorm }
  exact ⟨U, hf⟩


private theorem ordered_scalar_smooth {W : Set V4} (hW : IsOpen W) {s : V4 → ℝ}
    (hs : ContDiffOn ℝ ∞ s W) (word : List Axis) :
    ContDiffOn ℝ ∞ (word.foldr directional s) W := by
  induction word with
  | nil => exact hs
  | cons i word ih =>
      exact (ih.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const

private theorem scalar_factor_test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set V4} (hW : IsOpen W) {s : V4 → ℝ} (hs : ContDiffOn ℝ ∞ s W)
    {v : V4 → F} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hvW : tsupport v ⊆ W) :
    ContDiff ℝ ∞ (fun x => s x • v x) ∧
      HasCompactSupport (fun x => s x • v x) ∧ tsupport (fun x => s x • v x) ⊆ W := by
  refine ⟨?_, hvc.smul_left, (tsupport_smul_subset_right s v).trans hvW⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ W
  · exact ((hs x hx).contDiffAt (hW.mem_nhds hx)).smul hv.contDiffAt
  · have hxv : x ∉ tsupport v := fun a => hx (hvW a)
    rw [notMem_tsupport_iff_eventuallyEq] at hxv
    apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [hxv] with y hy
    rw [show v y = 0 from hy, smul_zero]

private theorem inner_integrable_of_memLp {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : Measure X} {f g : X → F}
    (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    Integrable (fun x => inner ℝ (f x) (g x)) m := by
  apply (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem weak_scalar_product {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {W : Set V4} (hW : IsOpen W) (i : Axis) {s : V4 → ℝ}
    (hs : ContDiffOn ℝ ∞ s W)
    {f g : V4 → F}
    (hf : MemLp f 2 (volume.restrict W)) (hg : MemLp g 2 (volume.restrict W))
    (hw : ∀ v : V4 → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
      (∫ x, inner ℝ (g x) (v x) ∂(volume.restrict W)) =
        -(∫ x, inner ℝ (f x) (directional i v x) ∂(volume.restrict W)))
    (v : V4 → F) (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hvW : tsupport v ⊆ W) :
    (∫ x, inner ℝ (directional i s x • f x + s x • g x) (v x) ∂(volume.restrict W)) =
      -(∫ x, inner ℝ (s x • f x) (directional i v x) ∂(volume.restrict W)) := by
  let m : Measure V4 := volume.restrict W
  let sv := fun x => s x • v x
  let sdv := fun x => s x • directional i v x
  let dsv := fun x => directional i s x • v x
  have hsv := scalar_factor_test hW hs hv hvc hvW
  have hdv : ContDiff ℝ ∞ (directional i v) :=
    (hv.fderiv_right (by simp)).clm_apply contDiff_const
  have hdvc : HasCompactSupport (directional i v) := hvc.fderiv_apply ℝ (axis i)
  have hdvW : tsupport (directional i v) ⊆ W :=
    (tsupport_fderiv_apply_subset ℝ (axis i)).trans hvW
  have hsdv := scalar_factor_test hW hs hdv hdvc hdvW
  have hds : ContDiffOn ℝ ∞ (directional i s) W :=
    (hs.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
  have hdsv := scalar_factor_test hW hds hv hvc hvW
  have ha (x : V4) (hx : x ∈ W) : directional i sv x = sdv x + dsv x := by
    have hsx := ((hs x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (fun y => s y • v y) x (axis i) = _
    rw [fderiv_fun_smul hsx (hv.differentiable (by simp) x)]
    rfl
  have h1 : Integrable (fun x => inner ℝ (f x) (sdv x)) m :=
    inner_integrable_of_memLp hf (hsdv.1.continuous.memLp_of_hasCompactSupport hsdv.2.1)
  have h2 : Integrable (fun x => inner ℝ (f x) (dsv x)) m :=
    inner_integrable_of_memLp hf (hdsv.1.continuous.memLp_of_hasCompactSupport hdsv.2.1)
  have h3 := hw sv hsv.1 hsv.2.1 hsv.2.2
  have hsplit :
      (∫ x, inner ℝ (f x) (directional i sv x) ∂m) =
        (∫ x, inner ℝ (f x) (sdv x) ∂m) + (∫ x, inner ℝ (f x) (dsv x) ∂m) := by
    calc
      _ = ∫ x, (inner ℝ (f x) (sdv x) + inner ℝ (f x) (dsv x)) ∂m := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure V4))] with x hx
        rw [ha x hx, inner_add_right]
      _ = _ := integral_add h1 h2
  change (∫ x, inner ℝ (g x) (sv x) ∂m) = -(∫ x, inner ℝ (f x) (directional i sv x) ∂m) at h3
  rw [hsplit] at h3
  have hpair : ∀ (a : ℝ) (w u : F),
      inner ℝ (a • w) u = inner ℝ w (a • u) := by
    intro a w u
    simp only [real_inner_smul_left, real_inner_smul_right]
  change (∫ x, inner ℝ (directional i s x • f x + s x • g x) (v x) ∂m) =
    -(∫ x, inner ℝ (s x • f x) (directional i v x) ∂m)
  simp only [inner_add_left, hpair]
  change (∫ x, (inner ℝ (f x) (dsv x) + inner ℝ (g x) (sv x)) ∂m) =
    -(∫ x, inner ℝ (f x) (sdv x) ∂m)
  have h4 : Integrable (fun x => inner ℝ (g x) (sv x)) m :=
    inner_integrable_of_memLp hg (hsv.1.continuous.memLp_of_hasCompactSupport hsv.2.1)
  rw [integral_add h2 h4]
  linarith

private def choose (word : List Axis) (mask : Fin word.length → Bool) (flag : Bool) : List Axis :=
  ((word.zip (List.ofFn mask)).filter (fun ia => ia.2 == flag)).map Prod.fst

private theorem choose_length (word : List Axis) (mask : Fin word.length → Bool) (flag : Bool) :
    (choose word mask flag).length ≤ word.length := by
  rw [choose, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

private theorem choose_cons (i : Axis) (w : List Axis) (head : Bool)
    (m : Fin w.length → Bool) (flag : Bool) :
    choose (i :: w) (Fin.cons head m) flag =
      if head = flag then i :: choose w m flag else choose w m flag := by
  cases head <;> cases flag <;>
    simp [choose, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.zip_cons_cons]

private def masksCons (n : ℕ) : (Bool × (Fin n → Bool)) ≃ (Fin (n+1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun m := (m 0, Fin.tail m)
  left_inv p := by rcases p with ⟨b,m⟩; simp
  right_inv m := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl

private def derivativeTerm (s : V4 → ℝ) (word : List Axis) (mask : Fin word.length → Bool) :
    V4 → ℝ := (choose word mask true).foldr directional s

private def weakValue {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : V4 → ℝ) (jets : List Axis → V4 → F) (word : List Axis) (x : V4) : F :=
  ∑ mask : Fin word.length → Bool, derivativeTerm s word mask x • jets (choose word mask false) x

private theorem weakValue_cons {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : V4 → ℝ) (jets : List Axis → V4 → F) (i : Axis) (word : List Axis) (x : V4) :
    weakValue s jets (i :: word) x =
      ∑ mask : Fin word.length → Bool,
        (directional i (derivativeTerm s word mask) x • jets (choose word mask false) x +
          derivativeTerm s word mask x • jets (i :: choose word mask false) x) := by
  let f (m : Fin (word.length+1) → Bool) :=
    derivativeTerm s (i :: word) m x • jets (choose (i :: word) m false) x
  change (∑ m, f m) = _
  calc
    _ = ∑ p : Bool × (Fin word.length → Bool), f (masksCons word.length p) :=
      (Equiv.sum_comp (masksCons word.length) f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      simp [f, masksCons, derivativeTerm, choose_cons]

private abbrev OrderedWords (r : ℕ) := Σ k : Fin (r+1), Fin k.val → Axis

private theorem index_ordered_word {r : ℕ} (word : List Axis) (hw : word.length ≤ r) :
    ∃ a : OrderedWords r, List.ofFn a.2 = word :=
  ⟨⟨⟨word.length, Nat.lt_succ_of_le hw⟩, word.get⟩, List.ofFn_get word⟩

private theorem bounded_word_coefficients {U W : Set V4} (hU : IsOpen U)
    (hW : IsCompact (closure W)) (hWU : closure W ⊆ U) {s : V4 → ℝ}
    (hs : ContDiffOn ℝ ∞ s U) (r : ℕ) :
    ∃ C > (0 : ℝ), ∀ word : List Axis, word.length ≤ r →
      ∀ x ∈ W, ‖word.foldr directional s x‖ ≤ C := by
  classical
  have hB (a : OrderedWords r) : ∃ C : ℝ, ∀ x ∈ closure W,
      ‖(List.ofFn a.2).foldr directional s x‖ ≤ C :=
    hW.exists_bound_of_continuousOn ((ordered_scalar_smooth hU hs (List.ofFn a.2)).continuousOn.mono hWU)
  choose C hC using hB
  refine ⟨1 + ∑ a : OrderedWords r, |C a|, ?_, ?_⟩
  · have hn : 0 ≤ ∑ a : OrderedWords r, |C a| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  · intro word hw x hx
    obtain ⟨a, ha⟩ := index_ordered_word word hw
    rw [← ha]
    have h1 : |C a| ≤ ∑ b : OrderedWords r, |C b| :=
      Finset.single_le_sum (f := fun b : OrderedWords r => |C b|)
        (fun b _ => abs_nonneg (C b)) (Finset.mem_univ a)
    exact (hC a x (subset_closure hx)).trans ((le_abs_self _).trans (h1.trans (by linarith)))

private theorem bounded_coefficient_memLp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {W : Set V4} (hW : IsOpen W) {a : V4 → ℝ} (ha : ContinuousOn a W)
    {C : ℝ} (hC : ∀ x ∈ W, ‖a x‖ ≤ C) (v : Lp F 2 (volume.restrict W)) :
    MemLp (fun x => a x • v x) 2 (volume.restrict W) := by
  classical
  have hAE : ∀ᵐ x ∂(volume.restrict W), x ∈ W := ae_restrict_mem hW.measurableSet
  have hm : AEStronglyMeasurable a (volume.restrict W) :=
    (measurable_chart_piecewise hW ha 0).aestronglyMeasurable.congr
      (hAE.mono fun x hx => Set.piecewise_eq_of_mem _ _ _ hx)
  apply (Lp.memLp v).of_le_mul (c := C) (hm.smul (Lp.aestronglyMeasurable v))
  exact hAE.mono fun x hx => by
    change ‖a x • v x‖ ≤ C * ‖v x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

/-- Ordered derivatives act on the scalar factor or the jet according to each literal mask. -/
private theorem all_order_weak_scalar {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U W : Set V4} (hU : IsOpen U) (hW : IsOpen W)
    (hComp : IsCompact (closure W)) (hUW : closure W ⊆ U)
    (s : V4 → ℝ) (hs : ContDiffOn ℝ ∞ s U) (r : ℕ) :
    let m := (volume : Measure V4).restrict W
    let H := Lp F 2 m
    let Weak := fun (jets : List Axis → H) =>
      ∀ (word : List Axis) (i : Axis), word.length < r →
        ∀ v : V4 → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
          (∫ x : V4, inner ℝ (jets (i :: word) x) (v x) ∂m) =
            -(∫ x : V4, inner ℝ (jets word x) (directional i v x) ∂m)
    ∃ D > (0 : ℝ), ∀ jets : List Axis → H, Weak jets →
      ∃ moved : List Axis → H, Weak moved ∧
        (∀ word, word.length ≤ r →
          (fun x => moved word x) =ᵐ[m] weakValue s (fun q x => jets q x) word) ∧
        (∀ word, word.length ≤ r →
          ‖moved word‖ ^ 2 ≤ D * ∑ a : OrderedWords r, ‖jets (List.ofFn a.2)‖ ^ 2) ∧
        ∀ K : Set V4,
          (∀ word : List Axis, word.length ≤ r → ∀ᵐ x : V4 ∂m, x ∉ K → jets word x = 0) →
          ∀ word : List Axis, word.length ≤ r → ∀ᵐ x : V4 ∂m, x ∉ K → moved word x = 0 := by
  classical
  intro m H Weak
  have hsub : W ⊆ U := subset_closure.trans hUW
  obtain ⟨C, hCpos, hC⟩ := bounded_word_coefficients hU hComp hUW hs r
  let N : ℝ := (2 : ℝ)^r
  have hNpos : 0 < N := pow_pos (by norm_num) r
  refine ⟨(N*C)^2, sq_pos_of_pos (mul_pos hNpos hCpos), ?_⟩
  intro jets hWeak
  have hWordMem (word : List Axis) (hw : word.length ≤ r) (z : H) :
      MemLp (fun x => word.foldr directional s x • z x) 2 m :=
    bounded_coefficient_memLp hW ((ordered_scalar_smooth hU hs word).continuousOn.mono hsub)
      (hC word hw) z
  let weighted (word : List Axis) (hw : word.length ≤ r) (z : H) : H :=
    (hWordMem word hw z).toLp _
  have hWeighted (word : List Axis) (hw : word.length ≤ r) (z : H) :
      (fun x => weighted word hw z x) =ᵐ[m] fun x => word.foldr directional s x • z x :=
    (hWordMem word hw z).coeFn_toLp
  have hWeightedBound (word : List Axis) (hw : word.length ≤ r) (z : H) :
      ‖weighted word hw z‖ ≤ C * ‖z‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hWeighted word hw z, ae_restrict_mem hW.measurableSet (μ := (volume : Measure V4))]
      with x hx hxW
    change ‖weighted word hw z x‖ ≤ C * ‖z x‖
    rw [hx, norm_smul]
    exact mul_le_mul_of_nonneg_right (hC word hw x hxW) (norm_nonneg _)
  let moved (word : List Axis) : H := if h : word.length ≤ r then
    ∑ mask : Fin word.length → Bool,
      weighted (choose word mask true) ((choose_length word mask true).trans h)
        (jets (choose word mask false))
    else 0
  have hAE (word : List Axis) (hw : word.length ≤ r) :
      (fun x => moved word x) =ᵐ[m] weakValue s (fun q x => jets q x) word := by
    unfold moved
    rw [dite_eq_left hw]
    apply (Lp.coeFn_fun_finsetSum _ _).trans
    have hEvery : ∀ᵐ x ∂m, ∀ mask : Fin word.length → Bool,
        weighted (choose word mask true) ((choose_length word mask true).trans hw)
            (jets (choose word mask false)) x =
          derivativeTerm s word mask x • jets (choose word mask false) x :=
      ae_all_iff.mpr fun mask =>
        hWeighted (choose word mask true) ((choose_length word mask true).trans hw)
          (jets (choose word mask false))
    filter_upwards [hEvery] with x hx
    exact Finset.sum_congr rfl (fun mask _ => hx mask)
  refine ⟨moved, ?_, hAE, ?_, ?_⟩
  · intro word i hw v hv hvc hvW
    let wFalse (mask : Fin word.length → Bool) := choose word mask false
    let wTrue (mask : Fin word.length → Bool) := choose word mask true
    let a (mask : Fin word.length → Bool) := derivativeTerm s word mask
    let low (mask : Fin word.length → Bool) := fun x => a mask x • jets (wFalse mask) x
    let high (mask : Fin word.length → Bool) := fun x =>
      directional i (a mask) x • jets (wFalse mask) x + a mask x • jets (i :: wFalse mask) x
    have hLow (mask : Fin word.length → Bool) : MemLp (low mask) 2 m :=
      hWordMem (wTrue mask) ((choose_length word mask true).trans hw.le) _
    have hHigh (mask : Fin word.length → Bool) : MemLp (high mask) 2 m := by
      have hlen : (i :: wTrue mask).length ≤ r := by
        have hh := choose_length word mask true
        change (wTrue mask).length ≤ word.length at hh
        simp only [List.length_cons]
        omega
      exact (hWordMem (i :: wTrue mask) hlen _).add
        (hWordMem (wTrue mask) ((choose_length word mask true).trans hw.le) _)
    have hV : MemLp v 2 m := hv.continuous.memLp_of_hasCompactSupport hvc
    have hDv' : ContDiff ℝ ∞ (directional i v) :=
      (hv.fderiv_right (by simp)).clm_apply contDiff_const
    have hDv : MemLp (directional i v) 2 m :=
      hDv'.continuous.memLp_of_hasCompactSupport (hvc.fderiv_apply ℝ (axis i))
    have hTerm (mask : Fin word.length → Bool) :
        (∫ x, inner ℝ (high mask x) (v x) ∂m) =
          -(∫ x, inner ℝ (low mask x) (directional i v x) ∂m) := by
      have hsm : ContDiffOn ℝ ∞ (a mask) W :=
        (ordered_scalar_smooth hU hs (wTrue mask)).mono hsub
      have hlen : (wFalse mask).length < r := (choose_length word mask false).trans_lt hw
      exact weak_scalar_product hW i hsm (Lp.memLp (jets (wFalse mask)))
        (Lp.memLp (jets (i :: wFalse mask))) (hWeak (wFalse mask) i hlen) v hv hvc hvW
    have hUp :
        (∫ x, inner ℝ (moved (i :: word) x) (v x) ∂m) =
          ∑ mask : Fin word.length → Bool, ∫ x, inner ℝ (high mask x) (v x) ∂m := by
      calc
        _ = ∫ x, ∑ mask : Fin word.length → Bool, inner ℝ (high mask x) (v x) ∂m := by
          apply integral_congr_ae
          filter_upwards [hAE (i :: word) (Nat.succ_le_of_lt hw)] with x hx
          rw [hx, weakValue_cons, sum_inner]
        _ = _ := integral_finsetSum _ (fun mask _ => inner_integrable_of_memLp (hHigh mask) hV)
    have hDown :
        (∫ x, inner ℝ (moved word x) (directional i v x) ∂m) =
          ∑ mask : Fin word.length → Bool, ∫ x, inner ℝ (low mask x) (directional i v x) ∂m := by
      calc
        _ = ∫ x, ∑ mask : Fin word.length → Bool, inner ℝ (low mask x) (directional i v x) ∂m := by
          apply integral_congr_ae
          filter_upwards [hAE word hw.le] with x hx
          rw [hx, weakValue, sum_inner]
        _ = _ := integral_finsetSum _ (fun mask _ => inner_integrable_of_memLp (hLow mask) hDv)
    rw [hUp, hDown, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun mask _ => hTerm mask)
  · intro word hw
    let J := ∑ a : OrderedWords r, ‖jets (List.ofFn a.2)‖ ^ 2
    have hJ : 0 ≤ J := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hmax (w : List Axis) (hl : w.length ≤ r) : ‖jets w‖ ≤ Real.sqrt J := by
      obtain ⟨a, ha⟩ := index_ordered_word w hl
      rw [← ha]
      apply Real.le_sqrt_of_sq_le
      exact Finset.single_le_sum (f := fun b : OrderedWords r => ‖jets (List.ofFn b.2)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    let T (mask : Fin word.length → Bool) := weighted (choose word mask true)
      ((choose_length word mask true).trans hw) (jets (choose word mask false))
    have hT (mask : Fin word.length → Bool) : ‖T mask‖ ≤ C * Real.sqrt J := by
      have hA := hWeightedBound (choose word mask true) ((choose_length word mask true).trans hw)
        (jets (choose word mask false))
      exact hA.trans (mul_le_mul_of_nonneg_left
        (hmax (choose word mask false) ((choose_length word mask false).trans hw)) hCpos.le)
    have hN : (Fintype.card (Fin word.length → Bool) : ℝ) ≤ N := by
      simp [N, Fintype.card_fun]
      exact pow_le_pow_right₀ (by norm_num) hw
    have hL : ‖moved word‖ ≤ (N*C) * Real.sqrt J := by
      unfold moved
      rw [dite_eq_left hw]
      calc
        ‖∑ mask : Fin word.length → Bool, T mask‖ ≤ ∑ mask : Fin word.length → Bool, ‖T mask‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _mask : Fin word.length → Bool, C * Real.sqrt J :=
          Finset.sum_le_sum (fun mask _ => hT mask)
        _ = (Fintype.card (Fin word.length → Bool) : ℝ) * (C * Real.sqrt J) := by simp [nsmul_eq_mul]
        _ ≤ (N*C) * Real.sqrt J := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hN (mul_nonneg hCpos.le (Real.sqrt_nonneg J))
    calc
      ‖moved word‖ ^ 2 ≤ ((N*C) * Real.sqrt J) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hL _
      _ = (N*C)^2 * J := by rw [mul_pow, Real.sq_sqrt hJ]
  · intro K hK word hw
    have hEach : ∀ᵐ x ∂m, ∀ mask : Fin word.length → Bool, x ∉ K →
        jets (choose word mask false) x = 0 :=
      ae_all_iff.mpr fun mask => hK (choose word mask false) ((choose_length word mask false).trans hw)
    filter_upwards [hAE word hw, hEach] with x hx hZero hxK
    rw [hx, weakValue]
    exact Finset.sum_eq_zero fun mask _ => by rw [hZero mask hxK, smul_zero]

set_option linter.unusedVariables false in
theorem the_same_actual_body_measure_has_its_unitary_density_and_ordered_weak_jet_conjugation :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →

  let Aref := S.reference.val.val;
  let vol := (volume : Measure (Model 4));
  let V := Model 4;
  let b := stdOrthonormalBasis ℝ ad;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  ∀ (a₀ : P) (L : V ≃L[ℝ] V) (Uhat O : Set V),
    let c := extChartAt (𝓡 4) a₀;
    let coord := fun x : V => c a₀ + L x;
    let qMap := fun x : V => c.symm (coord x);
    let U := AdjointTensorChartReadout.chartDomain E J a₀;
    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
    let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a₀ (coord x);
    let ΩO := c.source ∩ c ⁻¹' (coord '' O);
    let flat := vol.restrict O;
    let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
    IsOpen Uhat → IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
    Uhat ⊆ coord ⁻¹' U →
    ContDiffOn ℝ ∞ ρ Uhat → (∀ x ∈ Uhat, 0 < ρ x) →
    Measure.map qMap phys = μ.restrict ΩO →
    ∀ (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F],
      let H := Lp F 2 flat;
      let Physical := Lp F 2 (μ.restrict ΩO);
      let δ := fun (i : Fin 4) (f : V → F) x => fderiv ℝ f x (d i);
      let δs := fun (i : Fin 4) (f : V → ℝ) x => fderiv ℝ f x (d i);
      let Weak := fun (r : ℕ) (jets : List (Fin 4) → H) =>
        ∀ (word : List (Fin 4)) (i : Fin 4), word.length < r →
          ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
            (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
              -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂flat);
      let factor := fun (reciprocal : Bool) (x : V) =>
        if reciprocal then (Real.sqrt (ρ x))⁻¹ else Real.sqrt (ρ x);
      let chooseWord := fun (word : List (Fin 4)) (mask : Fin word.length → Bool) (flag : Bool) =>
        ((word.zip (List.ofFn mask)).filter (fun ia => ia.2 == flag)).map Prod.fst;
      let Words := fun r : ℕ => Σ k : Fin (r+1), Fin k.val → Fin 4;
      ∃ U : Physical ≃ₗᵢ[ℝ] H,
        (∀ z : Physical, (fun x : V => U z x) =ᵐ[flat]
          fun x => Real.sqrt (ρ x) • z (qMap x)) ∧
        (∀ z : H, (fun x : V => U.symm z (qMap x)) =ᵐ[flat]
          fun x => (Real.sqrt (ρ x))⁻¹ • z x) ∧
        ∀ (r : ℕ) (reciprocal : Bool), ∃ D > (0 : ℝ),
          ∀ jets : List (Fin 4) → H, Weak r jets →
          ∃ moved : List (Fin 4) → H,
            Weak r moved ∧
            (∀ word, word.length ≤ r →
              (fun x : V => moved word x) =ᵐ[flat] fun x =>
                ∑ mask : Fin word.length → Bool,
                  ((chooseWord word mask true).foldr δs (factor reciprocal) x) •
                    (jets (chooseWord word mask false) x)) ∧
            (∀ word, word.length ≤ r →
              ‖moved word‖ ^ 2 ≤ D * ∑ a : Words r, ‖jets (List.ofFn a.2)‖ ^ 2) ∧
            ∀ K : Set V,
              (∀ word, word.length ≤ r → ∀ᵐ x : V ∂flat, x ∉ K → jets word x = 0) →
                ∀ word, word.length ≤ r → ∀ᵐ x : V ∂flat, x ∉ K → moved word x = 0 := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g _Dref μ ad _hGeo Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan _hMeas
    Aref vol V b d _hWt _hWtPos a₀ L Uhat O c coord qMap U jac ρ ΩO flat phys
    hUhat hO hCompact hClosure hChart hρ hρPos hMap F _ _ _ H Physical δ δs Weak factor chooseWord Words
  have hSub : O ⊆ Uhat := subset_closure.trans hClosure
  have hTarget (x : V) (hx : x ∈ O) : coord x ∈ c.target :=
    (hChart (hSub hx)).1
  have hCont : Continuous coord := continuous_const.add L.continuous
  have hQc : ContinuousOn qMap O :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a₀).comp hCont.continuousOn hTarget
  let undo := fun z : V => L.symm (z - c a₀)
  have hUndo : Continuous undo := L.symm.continuous.comp (continuous_id.sub continuous_const)
  have hLeft (x : V) : undo (coord x) = x := by
    change L.symm (c a₀ + L x - c a₀) = x
    rw [add_sub_cancel_left, L.symm_apply_apply]
  have hRight (z : V) : coord (undo z) = z := by
    change c a₀ + L (L.symm (z - c a₀)) = z
    rw [L.apply_symm_apply]
    abel
  have hImage : coord '' O = undo ⁻¹' O := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change undo (coord x) ∈ O
      rwa [hLeft]
    · intro hz
      exact ⟨undo z, hz, hRight z⟩
  have hΩ : IsOpen ΩO := by
    change IsOpen (c.source ∩ c ⁻¹' (coord '' O))
    rw [hImage]
    exact (continuousOn_extChartAt (I := 𝓡 4) a₀).isOpen_inter_preimage
      (isOpen_extChartAt_source a₀) (hO.preimage hUndo)
  let qLocal := O.piecewise qMap (fun _ => a₀)
  let xMap := fun q : P => undo (c q)
  let xLocal := ΩO.piecewise xMap (fun _ => (0 : V))
  have hqL : Measurable qLocal := measurable_chart_piecewise hO hQc a₀
  have hxC : ContinuousOn xMap ΩO :=
    hUndo.continuousOn.comp ((continuousOn_extChartAt (I := 𝓡 4) a₀).mono inter_subset_left)
      (mapsTo_univ _ _)
  have hxL : Measurable xLocal := measurable_chart_piecewise hΩ hxC 0
  have hxO : ∀ᵐ x ∂flat, x ∈ O := ae_restrict_mem hO.measurableSet
  have hPhysAC : phys ≪ flat := withDensity_absolutelyContinuous _ _
  have hPhysO : ∀ᵐ x ∂phys, x ∈ O := hPhysAC.ae_le hxO
  have hqAE : qLocal =ᵐ[phys] qMap := hPhysO.mono fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hqMP : MeasurePreserving qLocal phys (μ.restrict ΩO) :=
    ⟨hqL, (Measure.map_congr hqAE).trans hMap⟩
  have hLeftAE : ∀ᵐ x ∂phys, xLocal (qLocal x) = x := by
    filter_upwards [hPhysO] with x hx
    have ht := hTarget x hx
    have hqO : qMap x ∈ ΩO :=
      ⟨c.map_target ht, x, hx, (c.right_inv ht).symm⟩
    rw [show qLocal x = qMap x from Set.piecewise_eq_of_mem _ _ _ hx]
    rw [show xLocal (qMap x) = xMap (qMap x) from Set.piecewise_eq_of_mem _ _ _ hqO]
    change undo (c (c.symm (coord x))) = x
    rw [c.right_inv ht, hLeft]
  have hRightAE : ∀ᵐ q ∂(μ.restrict ΩO), qLocal (xLocal q) = q := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet (μ := μ)] with q hq
    have hx : xMap q ∈ O := by
      obtain ⟨x,hx,he⟩ := hq.2
      change undo (c q) ∈ O
      rw [← he, hLeft]
      exact hx
    rw [show xLocal q = xMap q from Set.piecewise_eq_of_mem _ _ _ hq]
    rw [show qLocal (xMap q) = qMap (xMap q) from Set.piecewise_eq_of_mem _ _ _ hx]
    change c.symm (coord (undo (c q))) = q
    rw [hRight, c.left_inv hq.1]
  obtain ⟨Q,hQ⟩ := inverse_pullback_isometry (F := F)
    phys (μ.restrict ΩO) qLocal xLocal hqMP hxL hLeftAE hRightAE
  have hρAE : AEMeasurable ρ flat :=
    (measurable_chart_piecewise hO (hρ.continuousOn.mono hSub) 0).aemeasurable.congr
      (hxO.mono fun x hx => Set.piecewise_eq_of_mem _ _ _ hx)
  have hposAE : ∀ᵐ x ∂flat, 0 < ρ x := hxO.mono fun x hx => hρPos x (hSub hx)
  have hFlatAC : flat ≪ phys := withDensity_absolutelyContinuous' hρAE.ennreal_ofReal
    (hposAE.mono fun _ h => (ENNReal.ofReal_pos.mpr h).ne')
  obtain ⟨D,hD⟩ := sqrt_density_isometry (F := F) flat ρ hρAE hposAE
  let total : Physical ≃ₗᵢ[ℝ] H := Q.trans D
  have hForward (z : Physical) : (fun x => total z x) =ᵐ[flat]
      fun x => Real.sqrt (ρ x) • z (qMap x) := by
    filter_upwards [hD (Q z), hFlatAC.ae_le (hQ z), hFlatAC.ae_le hqAE] with x hx hy hq
    change D (Q z) x = _
    rw [hx, hy, hq]
  refine ⟨total, hForward, ?_, ?_⟩
  · intro z
    have h := hForward (total.symm z)
    rw [total.apply_symm_apply z] at h
    filter_upwards [h, hposAE] with x hx hp
    rw [hx, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 hp).ne', one_smul]
  · intro r reciprocal
    have hS : ContDiffOn ℝ ∞ (fun x => Real.sqrt (ρ x)) Uhat :=
      hρ.sqrt (fun x hx => (hρPos x hx).ne')
    have hFactor : ContDiffOn ℝ ∞ (factor reciprocal) Uhat := by
      cases reciprocal
      · exact hS
      · exact hS.inv (fun x hx => (Real.sqrt_pos.2 (hρPos x hx)).ne')
    exact all_order_weak_scalar (F := F) hUhat hO hCompact hClosure (factor reciprocal) hFactor r

end KnotHolonomy.ProofExecution20261113.OriginalASDActualOrdinaryBodyUnitaryDensity
