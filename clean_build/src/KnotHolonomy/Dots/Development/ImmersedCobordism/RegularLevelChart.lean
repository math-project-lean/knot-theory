import KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceSmoothAtlas

/-! # Constructing actual ambient charts for regular scalar inequalities -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas

/-- A functional with an explicitly normalized transverse vector splits its space
into the actual scalar value and its actual kernel. -/
def functionalSplit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) : E ≃L[ℝ] ℝ × l.ker :=
  ({ toFun := fun x => (l x, ⟨x - l x • v, by simp [LinearMap.mem_ker, hv]⟩)
     invFun := fun q => q.1 • v + q.2
     left_inv := by intro x; dsimp; abel
     right_inv := by
       rintro ⟨t, k⟩
       apply Prod.ext
       · simp [hv, show l k = 0 from k.property]
       · apply Subtype.ext
         simp [hv, show l k = 0 from k.property]
     map_add' := by
       intro x y
       apply Prod.ext
       · exact map_add l x y
       · apply Subtype.ext
         simp only [map_add, add_smul, Prod.snd_add, Submodule.coe_add]
         abel
     map_smul' := by
       intro a x
       apply Prod.ext
       · exact map_smul l a x
       · apply Subtype.ext
         simp [map_smul, smul_sub, smul_smul]
    } : E ≃ₗ[ℝ] ℝ × l.ker).toContinuousLinearEquiv

abbrev firstCoordinateEquiv (n : ℕ) : EN (1 + n) ≃L[ℝ] ℝ × EN n :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := n)).trans
    ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).prodCongr (ContinuousLinearEquiv.refl ℝ (EN n)))

@[simp] theorem firstCoordinateEquiv_fst (n : ℕ) (x : EN (1 + n)) :
    (firstCoordinateEquiv n x).1 = x 0 := by rfl

/-- Complete any actual nonzero differential to an ambient linear coordinate chart
whose first coordinate is exactly that differential. -/
theorem exists_first_coordinate_completion (n : ℕ) (l : EN (1 + n) →L[ℝ] ℝ)
    (hl : l ≠ 0) : ∃ T : EN (1 + n) ≃L[ℝ] EN (1 + n), ∀ x, T x 0 = l x := by
  obtain ⟨w, hw⟩ : ∃ w, l w ≠ 0 := by
    by_contra h
    apply hl
    apply ContinuousLinearMap.ext
    intro x
    simpa using not_exists_not.mp h x
  let v := (l w)⁻¹ • w
  have hv : l v = 1 := by simp [v, hw]
  have hsurj : Surjective l := fun t => ⟨t • v, by simp [hv]⟩
  have hdim : Module.finrank ℝ l.ker = n := by
    have h := l.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj] at h
    simp at h
    omega
  let k : l.ker ≃L[ℝ] EN n :=
    (LinearEquiv.ofFinrankEq l.ker (EN n) (by simpa using hdim)).toContinuousLinearEquiv
  let T := (functionalSplit l v hv).trans
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr k).trans (firstCoordinateEquiv n).symm)
  refine ⟨T, ?_⟩
  intro x
  rw [← firstCoordinateEquiv_fst]
  change ((firstCoordinateEquiv n) ((firstCoordinateEquiv n).symm (l x, k _))).1 = l x
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- Replacing a chart's first linear coordinate by an actual scalar function. -/
def scalarChartMap (n : ℕ) (f : EN (1 + n) → ℝ) (p : EN (1 + n))
    (T : EN (1 + n) ≃L[ℝ] EN (1 + n)) (x : EN (1 + n)) : EN (1 + n) :=
  T (x - p) + (f x - T (x - p) 0) • EuclideanSpace.single 0 1

@[simp] theorem scalarChartMap_first (n : ℕ) (f : EN (1 + n) → ℝ) (p : EN (1 + n))
    (T : EN (1 + n) ≃L[ℝ] EN (1 + n)) (x : EN (1 + n)) :
    scalarChartMap n f p T x 0 = f x := by
  simp [scalarChartMap]

/-- A regular smooth inequality has a genuine smooth ambient chart with exact first coordinate. -/
theorem exists_scalar_chart (n : ℕ) (f : EN (1 + n) → ℝ) (p : EN (1 + n))
    (hf : ContDiff ℝ ∞ f) (hreg : fderiv ℝ f p ≠ 0) :
    ∃ e : OpenPartialHomeomorph (EN (1 + n)) (EN (1 + n)),
      p ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ x, e x 0 = f x := by
  obtain ⟨T, hT⟩ := exists_first_coordinate_completion n (fderiv ℝ f p) hreg
  let F := scalarChartMap n f p T
  have hF : ContDiff ℝ ∞ F := by
    unfold F scalarChartMap
    fun_prop
  have hD : HasFDerivAt F T.toContinuousLinearMap p := by
    have hlin : HasFDerivAt (fun x => T (x - p)) T.toContinuousLinearMap p := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using!
        T.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)
    have hzero : HasFDerivAt (fun x => f x - T (x - p) 0) (0 : EN (1 + n) →L[ℝ] ℝ) p := by
      have hproj := (PiLp.proj 2 (fun _ : Fin (1 + n) => ℝ) 0 : EN (1 + n) →L[ℝ] ℝ).hasFDerivAt.comp p hlin
      have heq : (PiLp.proj 2 (fun _ : Fin (1 + n) => ℝ) 0 : EN (1 + n) →L[ℝ] ℝ).comp T.toContinuousLinearMap =
          fderiv ℝ f p := by ext x; exact hT x
      rw [heq] at hproj
      simpa only [sub_self, Pi.sub_apply, Function.comp_def] using!
        (hf.differentiable (by simp) p).hasFDerivAt.sub hproj
    convert! hlin.add (hzero.smul_const (EuclideanSpace.single 0 1)) using 1
    simp
  obtain ⟨e, he, hp, hes, hei⟩ :=
    KnotHolonomy.Unknotting.DiagramEquivalence.exists_smooth_inverse_chart hF T hD
  exact ⟨e, hp, hes, hei, fun x => by rw [he]; exact scalarChartMap_first n f p T x⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
