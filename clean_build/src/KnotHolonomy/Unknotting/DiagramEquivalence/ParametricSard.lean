import KnotHolonomy.Unknotting.DiagramEquivalence.CurveImmersion
import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# Finite-dimensional parametric Sard theorem

Actual zero-set coordinates are constructed by the inverse function theorem.
Sard is then applied to the parameter projection in these coordinates.
-/

noncomputable section

open Set Function Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence

section Linear

variable {P X Y Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The two complementary projections in linear zero-set coordinates are
surjective simultaneously. This is the critical-point equivalence underlying
parameter transversality. -/
theorem surjective_zero_projection_iff (T : (P × X) ≃L[ℝ] (Y × Z)) :
    Surjective (fun z : Z => (T.symm (0, z)).1) ↔
      Surjective (fun x : X => (T (0, x)).1) := by
  constructor
  · intro h y
    obtain ⟨z, hz⟩ := h (T.symm (y, 0)).1
    refine ⟨(T.symm (y, 0)).2 - (T.symm (0, z)).2, ?_⟩
    have he : (0, (T.symm (y, 0)).2 - (T.symm (0, z)).2) =
        T.symm (y, 0) - T.symm (0, z) := by
      apply Prod.ext
      · simp [hz]
      · rfl
    dsimp only
    rw [he, map_sub, T.apply_symm_apply, T.apply_symm_apply]
    simp
  · intro h p
    obtain ⟨x, hx⟩ := h (-(T (p, 0)).1)
    have he : (T (p, x)).1 = 0 := by
      have hv : (p, x) = (p, 0) + (0, x) := by simp
      rw [hv, map_add]
      simp [hx]
    refine ⟨(T (p, x)).2, ?_⟩
    have ht : (0, (T (p, x)).2) = T (p, x) := by
      apply Prod.ext
      · exact he.symm
      · rfl
    dsimp only
    rw [ht, T.symm_apply_apply]

/-- Surjectivity of the projection of any family of zero tangent vectors,
together with surjectivity of the full derivative, forces slice surjectivity. -/
theorem surjective_slice_of_kernel_projection
    (D : (P × X) →L[ℝ] Y) (R : Z →L[ℝ] (P × X))
    (hD : Surjective D) (hDR : D.comp R = 0)
    (hR : Surjective (fun z => (R z).1)) :
    Surjective (fun x : X => D (0, x)) := by
  intro y
  obtain ⟨w, hw⟩ := hD y
  obtain ⟨z, hz⟩ := hR w.1
  refine ⟨w.2 - (R z).2, ?_⟩
  have he : (0, w.2 - (R z).2) = w - R z := by
    apply Prod.ext
    · simp [hz]
    · rfl
  have hzero : D (R z) = 0 := by
    have ht := congrArg (fun A : Z →L[ℝ] Y => A z) hDR
    exact ht
  dsimp only
  rw [he, map_sub, hw, hzero, sub_zero]

/-- A local zero parametrization has a critical parameter projection whenever
the corresponding original slice is critical. The zero identity is an actual
local identity of functions. -/
theorem slice_surjective_of_zero_projection
    {F : P × X → Y} {ψ : Z → P × X} {z : Z}
    (hF : DifferentiableAt ℝ F (ψ z)) (hψ : DifferentiableAt ℝ ψ z)
    (hzero : (F ∘ ψ) =ᶠ[𝓝 z] (fun _ => 0))
    (hD : Surjective (fderiv ℝ F (ψ z)))
    (hproj : Surjective (fderiv ℝ (fun w => (ψ w).1) z)) :
    Surjective (fderiv ℝ (fun x => F ((ψ z).1, x)) (ψ z).2) := by
  have hDR : (fderiv ℝ F (ψ z)).comp (fderiv ℝ ψ z) = 0 :=
    (hF.hasFDerivAt.comp z hψ.hasFDerivAt).unique
      ((hasFDerivAt_const (0 : Y) z).congr_of_eventuallyEq hzero)
  have hR : Surjective (fun w => (fderiv ℝ ψ z w).1) := by
    rw [hψ.hasFDerivAt.fst.fderiv] at hproj
    exact hproj
  have hs := hF.hasFDerivAt.comp (ψ z).2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) (ψ z).1 (ψ z).2)
  dsimp only [Function.comp_def] at hs
  rw [hs.fderiv]
  exact surjective_slice_of_kernel_projection _ _ hD hDR hR

end Linear

section ZeroChart

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y]

/-- An actual submersion chart whose first coordinate is exactly the given
function, obtained by adjoining a kernel coordinate and applying the inverse
function theorem. Its inverse on the zero first coordinate parametrizes the
actual zero set. -/
theorem exists_submersion_chart {F : V → Y} (hF : ContDiff ℝ ∞ F) (a : V)
    (hsurj : Surjective (fderiv ℝ F a)) :
    ∃ e : OpenPartialHomeomorph V (Y × ↥(fderiv ℝ F a).ker),
      (∀ v, (e v).1 = F v) ∧ a ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let D := fderiv ℝ F a
  have hright : D.HasRightInverse :=
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hsurj
  let T : V ≃L[ℝ] (Y × D.ker) :=
    ContinuousLinearEquiv.equivOfRightInverse D hright.rightInverse hright.rightInverse_rightInverse
  let R : V →L[ℝ] D.ker := (ContinuousLinearMap.snd ℝ Y D.ker).comp T.toContinuousLinearMap
  let G : V → Y × D.ker := fun v => (F v, R v)
  have hG : ContDiff ℝ ∞ G := hF.prodMk R.contDiff
  have hG' : HasFDerivAt G (T : V →L[ℝ] Y × D.ker) a := by
    convert (hF.differentiable (by simp) a).hasFDerivAt.prodMk R.hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext <;> rfl
  obtain ⟨e, he, hea, hes, het⟩ := exists_smooth_inverse_chart hG T hG'
  exact ⟨e, fun v => congrArg Prod.fst (he v), hea, hes, het⟩

end ZeroChart


section ParametricMeasure

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace P] [BorelSpace P]
  (ν : Measure P) [IsAddHaarMeasure ν]
  {F : P × X → Y} {U : Set X}

/-- Near each relevant zero, exceptional parameters are Haar-null. The local
zero coordinates and their critical-value nullity are constructed in the proof. -/
theorem local_bad_parameters_null_on {Ω : Set (P × X)}
    (hF : ContDiff ℝ ∞ F)
    (hsub : ∀ w : P × X, w ∈ Ω → F w = 0 → Surjective (fderiv ℝ F w))
    (a : P × X) (haΩ : a ∈ Ω) (ha0 : F a = 0) :
    ∃ W : Set (P × X), IsOpen W ∧ a ∈ W ∧
      ν (Prod.fst '' (W ∩ {w : P × X | w ∈ Ω ∧ F w = 0 ∧
        ¬ Surjective (fderiv ℝ (fun x => F (w.1, x)) w.2)})) = 0 := by
  obtain ⟨e, he, hea, hes, het⟩ := exists_submersion_chart hF a (hsub a haΩ ha0)
  let K := ↥(fderiv ℝ F a).ker
  let V : Set K := {z | (0, z) ∈ e.target}
  have hV : IsOpen V := e.open_target.preimage (continuous_const.prodMk continuous_id)
  let ψ : K → P × X := fun z => e.symm (0, z)
  let q : K → P := fun z => (ψ z).1
  have hψ : ∀ z ∈ V, ContDiffAt ℝ ∞ ψ z := by
    intro z hz
    exact (het.contDiffAt (e.open_target.mem_nhds hz)).comp z
      (contDiffAt_const.prodMk contDiffAt_id)
  have hψzero : ∀ z ∈ V, F (ψ z) = 0 := by
    intro z hz
    have ht := congrArg Prod.fst (e.right_inv hz)
    rw [he] at ht
    exact ht
  have hnull : ν (q '' (V ∩ {z | ¬ Surjective (fderiv ℝ q z)})) = 0 :=
    TauCeti.addHaar_image_criticalPoints_eq_zero ν hV (fun z hz => (hψ z hz).fst)
      (WithTop.coe_le_coe.mpr le_top)
  refine ⟨e.source, e.open_source, hea, measure_mono_null ?_ hnull⟩
  rintro p ⟨w, ⟨hw, hwΩ, hw0, hwcrit⟩, rfl⟩
  let z : K := (e w).2
  have hew : (0, z) = e w := by
    apply Prod.ext
    · rw [he, hw0]
    · rfl
  have hz : z ∈ V := by
    change (0, z) ∈ e.target
    rw [hew]
    exact e.map_source hw
  have hψz : ψ z = w := by
    dsimp only [ψ]
    rw [hew, e.left_inv hw]
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · intro hq
    have hzero : (F ∘ ψ) =ᶠ[𝓝 z] (fun _ => 0) :=
      Filter.eventuallyEq_of_mem (hV.mem_nhds hz) (fun t ht => hψzero t ht)
    have hD : Surjective (fderiv ℝ F (ψ z)) := by
      rw [hψz]
      exact hsub w hwΩ hw0
    have hs := slice_surjective_of_zero_projection (hF.differentiable (by simp) _)
      ((hψ z hz).differentiableAt (by simp)) hzero hD hq
    exact hwcrit (by simpa only [hψz] using hs)
  · change (ψ z).1 = w.1
    rw [hψz]


/-- **Parametric Sard, measure form.** If a smooth family is a submersion at
all relevant zeros, the parameters having a critical zero in their slice form
a Haar-null set. Countably many actual IFT zero charts are selected using
second countability; their nullity is derived from Sard, not assumed. -/
theorem addHaar_bad_parameters_eq_zero
    (hF : ContDiff ℝ ∞ F)
    (hsub : ∀ w : P × X, w.2 ∈ U → F w = 0 → Surjective (fderiv ℝ F w)) :
    ν (Prod.fst '' {w : P × X | w.2 ∈ U ∧ F w = 0 ∧
      ¬ Surjective (fderiv ℝ (fun x => F (w.1, x)) w.2)}) = 0 := by
  classical
  let S := {w : P × X | w.2 ∈ U ∧ F w = 0}
  let B := {w : P × X | w.2 ∈ U ∧ F w = 0 ∧
    ¬ Surjective (fderiv ℝ (fun x => F (w.1, x)) w.2)}
  have hlocal : ∀ a : S, ∃ W : Set (P × X), IsOpen W ∧ (a : P × X) ∈ W ∧
      ν (Prod.fst '' (W ∩ B)) = 0 := by
    intro a
    exact local_bad_parameters_null_on (Ω := {w : P × X | w.2 ∈ U})
      ν hF hsub a a.property.1 a.property.2
  choose W hWo hWa hWnull using hlocal
  let O : S → Set S := fun a => Subtype.val ⁻¹' W a
  have hOnhds : ∀ a : S, O a ∈ 𝓝 a := by
    intro a
    exact ((hWo a).preimage continuous_subtype_val).mem_nhds (hWa a)
  obtain ⟨s, hsc, hcover⟩ := TopologicalSpace.countable_cover_nhds hOnhds
  have hnull : ν (⋃ a ∈ s, Prod.fst '' (W a ∩ B)) = 0 :=
    (measure_biUnion_null_iff hsc).2 (fun a _ => hWnull a)
  apply measure_mono_null ?_ hnull
  rintro p ⟨w, hw, rfl⟩
  let a : S := ⟨w, hw.1, hw.2.1⟩
  have ha : a ∈ ⋃ b ∈ s, O b := by rw [hcover]; trivial
  obtain ⟨b, hbs, hab⟩ := mem_iUnion₂.mp ha
  exact mem_iUnion₂.mpr ⟨b, hbs, w, ⟨hab, hw⟩, rfl⟩

end ParametricMeasure

section Density

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : P × X → Y} {U : Set X}

/-- **Parametric transversality to zero.** For a smooth finite-dimensional
family which is a submersion at the relevant zeros, densely many parameters
have zero as a regular value on the chosen subset of the slice domain.
In particular, the chosen subset may be any open set. -/
theorem dense_regular_parameters
    (hF : ContDiff ℝ ∞ F)
    (hsub : ∀ w : P × X, w.2 ∈ U → F w = 0 → Surjective (fderiv ℝ F w)) :
    Dense {p : P | ∀ x ∈ U, F (p, x) = 0 →
      Surjective (fderiv ℝ (fun z => F (p, z)) x)} := by
  classical
  borelize P
  have hset : {p : P | ∀ x ∈ U, F (p, x) = 0 →
      Surjective (fderiv ℝ (fun z => F (p, z)) x)} =
      (Prod.fst '' {w : P × X | w.2 ∈ U ∧ F w = 0 ∧
        ¬ Surjective (fderiv ℝ (fun x => F (w.1, x)) w.2)})ᶜ := by
    ext p
    constructor
    · intro hp hbad
      obtain ⟨w, ⟨hwU, hw0, hwcrit⟩, hwp⟩ := hbad
      subst p
      exact hwcrit (hp w.2 hwU hw0)
    · intro hp x hx hzero
      by_contra hcrit
      exact hp ⟨(p, x), ⟨hx, hzero, hcrit⟩, rfl⟩
  rw [hset]
  exact interior_eq_empty_iff_dense_compl.1 <| Measure.interior_eq_empty_of_null <|
    addHaar_bad_parameters_eq_zero (ν := addHaar) hF hsub

/-- The practical parameter-derivative version: surjectivity of the parameter
partial derivative at each relevant zero suffices for densely many regular
slices. Both partial derivatives refer to the actual family compositions. -/
theorem dense_regular_parameters_of_parameter_surjective
    (hF : ContDiff ℝ ∞ F)
    (hparam : ∀ p x, x ∈ U → F (p, x) = 0 →
      Surjective (fderiv ℝ (fun q => F (q, x)) p)) :
    Dense {p : P | ∀ x ∈ U, F (p, x) = 0 →
      Surjective (fderiv ℝ (fun z => F (p, z)) x)} := by
  apply dense_regular_parameters hF
  intro w hwU hw0
  have hp := hparam w.1 w.2 hwU hw0
  have hd := (hF.differentiable (by simp) w).hasFDerivAt.comp w.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) w.1 w.2)
  dsimp only [Function.comp_def] at hd
  rw [hd.fderiv] at hp
  intro y
  obtain ⟨p, hp⟩ := hp y
  exact ⟨(p, 0), hp⟩

end Density

end KnotHolonomy.Unknotting.DiagramEquivalence




