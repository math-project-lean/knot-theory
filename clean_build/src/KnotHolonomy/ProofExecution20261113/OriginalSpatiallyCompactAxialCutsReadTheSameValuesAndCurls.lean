import KnotHolonomy.ProofExecution20261113.OriginalAxialScalarApproximantsControlTheCutCurlError
import KnotHolonomy.ProofExecution20261113.OriginalSpatiallyCompactCellApproximantsReadBothPhysicalValueAndCurl
import KnotHolonomy.ProofExecution20261113.OriginalAxialCutHasItsPhysicalSixCoordinates
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 20000000
open Set Filter Function MeasureTheory Manifold
open scoped ENNReal Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
open KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells (Axial)
open KnotHolonomy.ProofExecution20261113.OriginalJointReadingsConvergeOnOneAxialCell
open KnotHolonomy.ProofExecution20261113.OriginalClosedEndGraphHasSymmetricPhysicalCurl
open KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveHasSpatiallyCompactSmoothFiniteCellLimits
open KnotHolonomy.ProofExecution20261113.OriginalSpatiallyCompactCellApproximantsReadBothPhysicalValueAndCurl
open KnotHolonomy.ProofExecution20261113.OriginalAxialScalarApproximantsControlTheCutCurlError
open private physical_readings core_readings rotation from
  KnotHolonomy.ProofExecution20261113.OriginalSpatiallyCompactCellApproximantsReadBothPhysicalValueAndCurl
open private cut_memLp pack pack_zero pack_continuous from
  KnotHolonomy.ProofExecution20261113.OriginalAxialCutHasItsPhysicalSixCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalSpatiallyCompactAxialCutsReadTheSameValuesAndCurls

private abbrev Triple := EuclideanSpace ℝ (Fin 3)
private abbrev Sextuple := EuclideanSpace ℝ (Fin 6)

section Cut

private def cut (σ : ℝ) (χ χ' : ℝ → ℝ) (t : ℝ) (a b : Triple) : Sextuple :=
  pack ((1 - χ t) • a - (σ * χ' t) • b) ((1 - χ t) • a)

private theorem cut_left (σ : ℝ) (χ χ' : ℝ → ℝ) (t : ℝ) (a b : Triple)
    (h : χ t = 0 ∧ χ' t = 0) :
    cut σ χ χ' t a b = pack a a := by
  simp only [cut, h.1, h.2, sub_zero, one_smul, mul_zero, zero_smul]

private theorem cut_right (σ : ℝ) (χ χ' : ℝ → ℝ) (t : ℝ) (a b : Triple)
    (h : χ t = 1 ∧ χ' t = 0) :
    cut σ χ χ' t a b = 0 := by
  simp only [cut, h.1, h.2, sub_self, mul_zero, zero_smul, pack_zero]

private theorem off_cell (χ χ' : ℝ → ℝ)
    (hl : ∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0)
    (hr : ∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0)
    (t : ℝ) (ht : t ∉ Icc ((5 : ℝ) / 4) (7 / 4)) :
    χ' t = 0 := by
  by_cases h : t ≤ (5 : ℝ) / 4
  · exact (hl t h).2
  exact (hr t (le_of_not_ge fun h' => ht ⟨le_of_not_ge h, h'⟩)).2

-- The readings equal their finite sums on the closed cell. Globally
-- their products by the derivative still agree, including both ends.
private theorem remove_patch (σ : ℝ) (χ χ' : ℝ → ℝ)
    (hl : ∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0)
    (hr : ∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0)
    (t : ℝ) (a b c v u : Triple)
    (h : t ∈ Icc ((5 : ℝ) / 4) (7 / 4) → b = v ∧ c = u) :
    cut σ χ χ' t a b = cut σ χ χ' t a v ∧
    χ' t • (a - c) = χ' t • (a - u) := by
  by_cases ht : t ∈ Icc ((5 : ℝ) / 4) (7 / 4)
  · rw [(h ht).1, (h ht).2]
    exact ⟨rfl, rfl⟩
  simp only [cut, off_cell χ χ' hl hr t ht, mul_zero, zero_smul, and_self]

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y}

private theorem cut_properties
    (σ : ℝ) (χ χ' : ℝ → ℝ) (hχ : Continuous χ) (hd : Continuous χ')
    (hrange : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hl : ∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0)
    (hr : ∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0)
    (a b : ℝ × Y → Triple)
    (ha : MemLp a 2 (Axial.prod μ)) (hb : MemLp b 2 (Axial.prod μ)) :
    MemLp (fun x => cut σ χ χ' x.1 (a x) (b x)) 2 (Axial.prod μ) ∧
    (∀ x : ℝ × Y, x.1 ≤ (5 : ℝ) / 4 →
      cut σ χ χ' x.1 (a x) (b x) = pack (a x) (a x)) ∧
    (∀ x : ℝ × Y, (7 : ℝ) / 4 ≤ x.1 → cut σ χ χ' x.1 (a x) (b x) = 0) := by
  exact ⟨cut_memLp ha hb σ (5 / 4) (7 / 4) hχ hd hrange hl hr,
    fun x hx => cut_left σ χ χ' x.1 (a x) (b x) (hl x.1 hx),
    fun x hx => cut_right σ χ χ' x.1 (a x) (b x) (hr x.1 hx)⟩

end Cut

section Joint

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y}

private theorem tensor_sum [SFinite μ] {m : ℕ} (w : Fin m → ℝ → ℝ)
    (v : Fin m → Y → Triple) (hw : ∀ i, Continuous (w i))
    (hv : ∀ i, AEStronglyMeasurable (v i) μ) :
    AEStronglyMeasurable (fun x : ℝ × Y => ∑ i, w i x.1 • v i x.2) (Axial.prod μ) := by
  refine Finset.aestronglyMeasurable_fun_sum
    (f := fun i (x : ℝ × Y) => w i x.1 • v i x.2) Finset.univ ?_
  intro i _
  have ha : AEStronglyMeasurable (fun x : ℝ × Y => w i x.1) (Axial.prod μ) :=
    ((hw i).measurable.comp measurable_fst).aestronglyMeasurable
  have hb : AEStronglyMeasurable (fun x : ℝ × Y => v i x.2) (Axial.prod μ) :=
    (hv i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact ha.smul hb

-- Use the same spatial readings that define the closed graph. Each
-- raw core curl has an L² representative even before time is introduced.
private theorem core_measurable (K : Representative) (n : ℕ) (hnpos : 0 < n)
    (hn : (n : ℝ) ≠ 0) :
    let ζ := patchedConeMeasure K (n : ℝ)
    ∀ c : Core K n hn,
      AEStronglyMeasurable (valueRead K n c.val) ζ ∧
      AEStronglyMeasurable (fun q => rotation (jetRead K n hn c.val q)) ζ := by
  intro ζ
  obtain ⟨R, C, hR, hC⟩ :=
    physical_readings K n hnpos hn (5 / 4) (7 / 4) (by norm_num) (by norm_num)
  obtain ⟨_, hc⟩ := core_readings K n hn R C hR hC
  intro c
  refine ⟨c.property.2.2.1.aestronglyMeasurable, ?_⟩
  exact ((Lp.stronglyMeasurable (C (⟨graphRead K n hn c,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨c, rfl⟩)⟩ :
      ↥(closedGraph K n hn)))).aestronglyMeasurable).congr (hc c)

private theorem raw_measurable (K : Representative) (n : ℕ) (hnpos : 0 < n)
    (hn : (n : ℝ) ≠ 0) {m : ℕ} (b : Fin m → Core K n hn)
    (w : Fin m → ℝ → ℝ) (hw : ∀ i, Continuous (w i)) :
    let ζ := patchedConeMeasure K (n : ℝ)
    AEStronglyMeasurable (fun x : ℝ × Complement K =>
      ∑ i, w i x.1 • valueRead K n (b i).val x.2) (Axial.prod ζ) ∧
    AEStronglyMeasurable (fun x : ℝ × Complement K =>
      ∑ i, w i x.1 • rotation (jetRead K n hn (b i).val x.2)) (Axial.prod ζ) := by
  intro ζ
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  let _ : IsFiniteMeasure ζ := patchedConeMeasure_isFinite K hnReal
  have h := core_measurable K n hnpos hn
  exact ⟨tensor_sum (μ := ζ) w (fun i => valueRead K n (b i).val) hw
      (fun i => (h (b i)).1),
    tensor_sum (μ := ζ) w (fun i q => rotation (jetRead K n hn (b i).val q)) hw
      (fun i => (h (b i)).2)⟩

private theorem raw_cut_measurable (σ : ℝ) (χ χ' : ℝ → ℝ)
    (hχ : Continuous χ) (hd : Continuous χ')
    (a v u : ℝ × Y → Triple)
    (ha : AEStronglyMeasurable a (Axial.prod μ))
    (hv : AEStronglyMeasurable v (Axial.prod μ))
    (hu : AEStronglyMeasurable u (Axial.prod μ)) :
    AEStronglyMeasurable (fun x => cut σ χ χ' x.1 (a x) (v x)) (Axial.prod μ) ∧
    AEStronglyMeasurable (fun x => χ' x.1 • (a x - u x)) (Axial.prod μ) := by
  have hcoeff : AEStronglyMeasurable (fun x : ℝ × Y => 1 - χ x.1) (Axial.prod μ) :=
    ((continuous_const.sub hχ).measurable.comp measurable_fst).aestronglyMeasurable
  have hσ : AEStronglyMeasurable (fun x : ℝ × Y => σ * χ' x.1) (Axial.prod μ) :=
    ((continuous_const.mul hd).measurable.comp measurable_fst).aestronglyMeasurable
  have hd' : AEStronglyMeasurable (fun x : ℝ × Y => χ' x.1) (Axial.prod μ) :=
    (hd.measurable.comp measurable_fst).aestronglyMeasurable
  have hfirst := (hcoeff.smul ha).sub (hσ.smul hv)
  exact ⟨pack_continuous.comp_aestronglyMeasurable (hfirst.prodMk (hcoeff.smul ha)),
    hd'.smul (ha.sub hu)⟩

-- This is the only reverse passage from iterated a.e. statements to a
-- product a.e. identity. It is applied after both sides are measurable.
private theorem joint_formulas
    (liftEq : ∀ (d : ℕ) (f g : ℝ × Y → EuclideanSpace ℝ (Fin d)),
      AEStronglyMeasurable f (Axial.prod μ) → AEStronglyMeasurable g (Axial.prod μ) →
      (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, f (t,q) = g (t,q)) → f =ᵐ[Axial.prod μ] g)
    (σ : ℝ) (χ χ' : ℝ → ℝ) (hχ : Continuous χ) (hd : Continuous χ')
    (hl : ∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0)
    (hr : ∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0)
    (a b c v u : ℝ × Y → Triple)
    (ha : AEStronglyMeasurable a (Axial.prod μ))
    (hv : AEStronglyMeasurable v (Axial.prod μ))
    (hu : AEStronglyMeasurable u (Axial.prod μ))
    (hη : MemLp (fun x => cut σ χ χ' x.1 (a x) (b x)) 2 (Axial.prod μ))
    (hE : MemLp (fun x => χ' x.1 • (a x - c x)) 2 (Axial.prod μ))
    (h : ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, t ∈ Icc ((5 : ℝ) / 4) (7 / 4) →
      b (t,q) = v (t,q) ∧ c (t,q) = u (t,q)) :
    ∀ᵐ x ∂(Axial.prod μ),
      cut σ χ χ' x.1 (a x) (b x) = cut σ χ χ' x.1 (a x) (v x) ∧
      χ' x.1 • (a x - c x) = χ' x.1 • (a x - u x) := by
  obtain ⟨hcut, herr⟩ := raw_cut_measurable σ χ χ' hχ hd a v u ha hv hu
  have h₁ : ∀ᵐ x ∂(Axial.prod μ),
      cut σ χ χ' x.1 (a x) (b x) = cut σ χ χ' x.1 (a x) (v x) := by
    refine liftEq 6 _ _ hη.aestronglyMeasurable hcut ?_
    filter_upwards [h] with t ht
    filter_upwards [ht] with q hq
    exact (remove_patch σ χ χ' hl hr t (a (t,q)) (b (t,q)) (c (t,q)) (v (t,q)) (u (t,q)) hq).1
  have h₂ : ∀ᵐ x ∂(Axial.prod μ), χ' x.1 • (a x - c x) = χ' x.1 • (a x - u x) := by
    refine liftEq 3 _ _ hE.aestronglyMeasurable herr ?_
    filter_upwards [h] with t ht
    filter_upwards [ht] with q hq
    exact (remove_patch σ χ χ' hl hr t (a (t,q)) (b (t,q)) (c (t,q)) (v (t,q)) (u (t,q)) hq).2
  exact h₁.and h₂

end Joint

/-- One choice of spatially compact graph vectors and time functions supplies
the primitive, its physical spatial curl, the six components of the cut
and the error in the exterior derivative. The final two identities
contain only the finite sums and the given scalar representatives. -/
theorem spatially_compact_axial_cuts_read_the_same_values_and_curls :
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let X := ↥(closedGraph K n hn)
    let V := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    ∀ (a β : ℝ → X) (σ : ℝ),
    MemLp a 2 Axial → MemLp β 2 Axial →
    (∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂Axial) →
    ∀ A B₀ : ℝ × Complement K → V,
    MemLp A 2 (Axial.prod μ) → MemLp B₀ 2 (Axial.prod μ) →
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
      A (t,q) = (WithLp.ofLp (a t).val).1 q ∧
      B₀ (t,q) = (WithLp.ofLp (β t).val).1 q) →
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
      let J := (WithLp.ofLp (β t).val).2 q
      J (1,2) - J (2,1) = A (t,q) 0 ∧
      J (2,0) - J (0,2) = A (t,q) 1 ∧
      J (0,1) - J (1,0) = A (t,q) 2) →
    let ν := Axial.prod μ
    let Slice := Lp (Lp ℝ 2 μ) 2 Axial
    ∀ (L : Fin 3 → Slice) (Ln : ℕ → Fin 3 → Slice) (Pn : ℕ → Fin 3 → Lp ℝ 2 ν),
    (∀ i, Tendsto (fun j => Ln j i) atTop (𝓝 (L i))) →
    (∀ j i, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, Ln j i t q = Pn j i (t,q)) →
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, ∀ i : Fin 3, A (t,q) i = L i t q) →
    ∀ χ χ' : ℝ → ℝ, Continuous χ → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
      let l := (5 : ℝ) / 4
      let r := (7 : ℝ) / 4
      let ρ := Axial.restrict (Icc l r)
      let D := Core K n hn
      let inGraph := fun c : D => (⟨graphRead K n hn c,
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨c, rfl⟩)⟩ : X)
      ContinuousOn β (Icc l r) ∧ MemLp β 2 ρ ∧
      ∃ (m : ℕ → ℕ) (b : (j : ℕ) → Fin (m j) → D)
          (w : (j : ℕ) → Fin (m j) → ℝ → ℝ),
        (∀ j i, ContDiff ℝ ∞ (w j i) ∧ HasCompactSupport (w j i) ∧ tsupport (w j i) ⊆ Ioi 1) ∧
        (∀ j i, IsCompact (closure {q : Complement K | (b j i).val q ≠ 0})) ∧
        let F := fun (j : ℕ) (t : ℝ) => ∑ i, w j i t • inGraph (b j i)
        (∀ j, ∀ t ∈ Icc l r, ‖F j t - β t‖ < 1 / ((j : ℝ) + 1)) ∧
        (∀ j, MemLp (F j) 2 ρ ∧ MemLp (F j - β) 2 ρ) ∧
        Tendsto (fun j => eLpNorm (F j - β) 2 ρ) atTop (𝓝 0) ∧
        (∀ j, ContDiff ℝ ∞ (F j) ∧ HasCompactSupport (F j) ∧ tsupport (F j) ⊆ Ioi 1) ∧
        ∃ Bn Cn : ℕ → ℝ × Complement K → V,
          (∀ j, StronglyMeasurable (Bn j) ∧ MemLp (Bn j) 2 (Axial.prod μ) ∧
            StronglyMeasurable (Cn j) ∧ MemLp (Cn j) 2 (Axial.prod μ)) ∧
          (∀ j, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
            (t ∈ Icc l r →
              Bn j (t,q) = ∑ i, w j i t • valueRead K n (b j i).val q ∧
              Cn j (t,q) = ∑ i, w j i t •
                (let J := jetRead K n hn (b j i).val q
                 (WithLp.toLp 2 ![J (1,2) - J (2,1), J (2,0) - J (0,2),
                   J (0,1) - J (1,0)] : V))) ∧
            (t ∉ Icc l r → Bn j (t,q) = B₀ (t,q) ∧ Cn j (t,q) = A (t,q))) ∧
          Tendsto (fun j => ∫ z, ‖Bn j z - B₀ z‖ ^ 2 ∂(Axial.prod μ)) atTop (𝓝 0) ∧
          Tendsto (fun j => ∫ z, ‖Cn j z - A z‖ ^ 2 ∂(Axial.prod μ)) atTop (𝓝 0) ∧
          let An := fun j (x : ℝ × Complement K) => (WithLp.toLp 2 (fun i => Pn j i x) : V)
          let E := fun j (x : ℝ × Complement K) => χ' x.1 • (An j x - Cn j x)
          (∀ j, StronglyMeasurable (An j) ∧ MemLp (An j) 2 ν) ∧
          (∀ j, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, ∀ i : Fin 3, An j (t,q) i = Ln j i t q) ∧
          (∀ j, (∫ x, ‖An j x - A x‖ ^ 2 ∂ν) = ∑ i : Fin 3, ‖Ln j i - L i‖ ^ 2) ∧
          Tendsto (fun j => ∫ x, ‖An j x - A x‖ ^ 2 ∂ν) atTop (𝓝 0) ∧
          (∀ j, MemLp (E j) 2 ν) ∧
          (∀ j (x : ℝ × Complement K), x.1 ∉ Ioo l r → E j x = 0) ∧
          Tendsto (fun j => ∫ x, ‖E j x‖ ^ 2 ∂ν) atTop (𝓝 0) ∧
          (∀ H : ℝ, 0 ≤ H →
            (∀ j, Integrable (fun x => H * ‖E j x‖ ^ 2) ν) ∧
            Tendsto (fun j => ∫ x, H * ‖E j x‖ ^ 2 ∂ν) atTop (𝓝 0)) ∧
          let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
            WithLp.toLp 2 ![u 0, u 1, u 2, v 0, v 1, v 2]
          let d := fun t => 1 - χ t
          let η := fun j (x : ℝ × Complement K) =>
            six (d x.1 • An j x - (σ * χ' x.1) • Bn j x) (d x.1 • An j x)
          (∀ j, MemLp (η j) 2 ν) ∧
          (∀ j (x : ℝ × Complement K), x.1 ≤ l → η j x = six (An j x) (An j x)) ∧
          (∀ j (x : ℝ × Complement K), r ≤ x.1 → η j x = 0) ∧
          let value := fun j (x : ℝ × Complement K) =>
            ∑ i, w j i x.1 • valueRead K n (b j i).val x.2
          let curl := fun j (x : ℝ × Complement K) =>
            ∑ i, w j i x.1 •
              (let J := jetRead K n hn (b j i).val x.2
               (WithLp.toLp 2 ![J (1,2) - J (2,1), J (2,0) - J (0,2),
                 J (0,1) - J (1,0)] : V))
          (∀ j, AEStronglyMeasurable (value j) ν ∧ AEStronglyMeasurable (curl j) ν) ∧
          (∀ j, ∀ᵐ x ∂ν,
            η j x = six (d x.1 • An j x - (σ * χ' x.1) • value j x) (d x.1 • An j x) ∧
            E j x = χ' x.1 • (An j x - curl j x)) := by
  intro K n hnpos hn X V μ a β σ ha hβ hstep A B₀ hA hB hread hrows
    ν Slice L Ln Pn hL hP hcoords χ χ' hχ hd hrange hl hr l r ρ D inGraph
  have hl₁ : 1 < l := by norm_num [l]
  have hlr : l ≤ r := by norm_num [l, r]
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  let _ : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hnReal
  obtain ⟨hc, hβρ, m, b, w, hw, hb, herr, hm, hlim, hsmooth, Bn, Cn,
      hBC, hfield, hBnLim, hCnLim⟩ :=
    spatially_compact_cell_approximants_read_both_physical_value_and_curl K n hnpos hn
      a β σ ha hβ hstep A B₀ hA hB hread hrows l r hl₁ hlr
  refine ⟨hc, hβρ, m, b, w, hw, hb, ?_⟩
  intro F
  refine ⟨herr, hm, hlim, hsmooth, Bn, Cn, hBC, hfield, hBnLim, hCnLim, ?_⟩
  intro An E
  have hmC (j : ℕ) : MemLp (Cn j) 2 ν := (hBC j).2.2.2
  obtain ⟨hAn, hAnRow, hAnSq, hAnLim, hE, hEsupp, hELim, hH, liftEq⟩ :=
    axial_scalar_approximants_control_the_cut_curl_error μ L Ln Pn hL hP A hA hcoords
      Cn hmC hCnLim χ' hd (fun t ht => (hl t ht).2) (fun t ht => (hr t ht).2)
  refine ⟨hAn, hAnRow, hAnSq, hAnLim, hE, hEsupp, hELim, hH, ?_⟩
  intro six d η
  have hcut (j : ℕ) :=
    cut_properties σ χ χ' hχ hd hrange hl hr (An j) (Bn j) (hAn j).2 (hBC j).2.1
  refine ⟨fun j => (hcut j).1, fun j => (hcut j).2.1, fun j => (hcut j).2.2, ?_⟩
  intro value curl
  have raw (j : ℕ) : AEStronglyMeasurable (value j) ν ∧ AEStronglyMeasurable (curl j) ν :=
    raw_measurable K n hnpos hn (b j) (w j) (fun i => (hw j i).1.continuous)
  refine ⟨raw, ?_⟩
  intro j
  refine joint_formulas (μ := μ) liftEq σ χ χ' hχ hd hl hr (An j) (Bn j) (Cn j)
    (value j) (curl j) (hAn j).1.aestronglyMeasurable (raw j).1 (raw j).2
    (hcut j).1 (hE j) ?_
  filter_upwards [hfield j] with t ht
  filter_upwards [ht] with q hq
  exact hq.1

private theorem checkedExpected :
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let X := ↥(closedGraph K n hn)
    let V := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    ∀ (a β : ℝ → X) (σ : ℝ),
    MemLp a 2 Axial → MemLp β 2 Axial →
    (∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂Axial) →
    ∀ A B₀ : ℝ × Complement K → V,
    MemLp A 2 (Axial.prod μ) → MemLp B₀ 2 (Axial.prod μ) →
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
      A (t,q) = (WithLp.ofLp (a t).val).1 q ∧
      B₀ (t,q) = (WithLp.ofLp (β t).val).1 q) →
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
      let J := (WithLp.ofLp (β t).val).2 q
      J (1,2) - J (2,1) = A (t,q) 0 ∧
      J (2,0) - J (0,2) = A (t,q) 1 ∧
      J (0,1) - J (1,0) = A (t,q) 2) →
    let ν := Axial.prod μ
    let Slice := Lp (Lp ℝ 2 μ) 2 Axial
    ∀ (L : Fin 3 → Slice) (Ln : ℕ → Fin 3 → Slice) (Pn : ℕ → Fin 3 → Lp ℝ 2 ν),
    (∀ i, Tendsto (fun j => Ln j i) atTop (𝓝 (L i))) →
    (∀ j i, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, Ln j i t q = Pn j i (t,q)) →
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, ∀ i : Fin 3, A (t,q) i = L i t q) →
    ∀ χ χ' : ℝ → ℝ, Continuous χ → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
      let l := (5 : ℝ) / 4
      let r := (7 : ℝ) / 4
      let ρ := Axial.restrict (Icc l r)
      let D := Core K n hn
      let inGraph := fun c : D => (⟨graphRead K n hn c,
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨c, rfl⟩)⟩ : X)
      ContinuousOn β (Icc l r) ∧ MemLp β 2 ρ ∧
      ∃ (m : ℕ → ℕ) (b : (j : ℕ) → Fin (m j) → D)
          (w : (j : ℕ) → Fin (m j) → ℝ → ℝ),
        (∀ j i, ContDiff ℝ ∞ (w j i) ∧ HasCompactSupport (w j i) ∧ tsupport (w j i) ⊆ Ioi 1) ∧
        (∀ j i, IsCompact (closure {q : Complement K | (b j i).val q ≠ 0})) ∧
        let F := fun (j : ℕ) (t : ℝ) => ∑ i, w j i t • inGraph (b j i)
        (∀ j, ∀ t ∈ Icc l r, ‖F j t - β t‖ < 1 / ((j : ℝ) + 1)) ∧
        (∀ j, MemLp (F j) 2 ρ ∧ MemLp (F j - β) 2 ρ) ∧
        Tendsto (fun j => eLpNorm (F j - β) 2 ρ) atTop (𝓝 0) ∧
        (∀ j, ContDiff ℝ ∞ (F j) ∧ HasCompactSupport (F j) ∧ tsupport (F j) ⊆ Ioi 1) ∧
        ∃ Bn Cn : ℕ → ℝ × Complement K → V,
          (∀ j, StronglyMeasurable (Bn j) ∧ MemLp (Bn j) 2 (Axial.prod μ) ∧
            StronglyMeasurable (Cn j) ∧ MemLp (Cn j) 2 (Axial.prod μ)) ∧
          (∀ j, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
            (t ∈ Icc l r →
              Bn j (t,q) = ∑ i, w j i t • valueRead K n (b j i).val q ∧
              Cn j (t,q) = ∑ i, w j i t •
                (let J := jetRead K n hn (b j i).val q
                 (WithLp.toLp 2 ![J (1,2) - J (2,1), J (2,0) - J (0,2),
                   J (0,1) - J (1,0)] : V))) ∧
            (t ∉ Icc l r → Bn j (t,q) = B₀ (t,q) ∧ Cn j (t,q) = A (t,q))) ∧
          Tendsto (fun j => ∫ z, ‖Bn j z - B₀ z‖ ^ 2 ∂(Axial.prod μ)) atTop (𝓝 0) ∧
          Tendsto (fun j => ∫ z, ‖Cn j z - A z‖ ^ 2 ∂(Axial.prod μ)) atTop (𝓝 0) ∧
          let An := fun j (x : ℝ × Complement K) => (WithLp.toLp 2 (fun i => Pn j i x) : V)
          let E := fun j (x : ℝ × Complement K) => χ' x.1 • (An j x - Cn j x)
          (∀ j, StronglyMeasurable (An j) ∧ MemLp (An j) 2 ν) ∧
          (∀ j, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, ∀ i : Fin 3, An j (t,q) i = Ln j i t q) ∧
          (∀ j, (∫ x, ‖An j x - A x‖ ^ 2 ∂ν) = ∑ i : Fin 3, ‖Ln j i - L i‖ ^ 2) ∧
          Tendsto (fun j => ∫ x, ‖An j x - A x‖ ^ 2 ∂ν) atTop (𝓝 0) ∧
          (∀ j, MemLp (E j) 2 ν) ∧
          (∀ j (x : ℝ × Complement K), x.1 ∉ Ioo l r → E j x = 0) ∧
          Tendsto (fun j => ∫ x, ‖E j x‖ ^ 2 ∂ν) atTop (𝓝 0) ∧
          (∀ H : ℝ, 0 ≤ H →
            (∀ j, Integrable (fun x => H * ‖E j x‖ ^ 2) ν) ∧
            Tendsto (fun j => ∫ x, H * ‖E j x‖ ^ 2 ∂ν) atTop (𝓝 0)) ∧
          let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
            WithLp.toLp 2 ![u 0, u 1, u 2, v 0, v 1, v 2]
          let d := fun t => 1 - χ t
          let η := fun j (x : ℝ × Complement K) =>
            six (d x.1 • An j x - (σ * χ' x.1) • Bn j x) (d x.1 • An j x)
          (∀ j, MemLp (η j) 2 ν) ∧
          (∀ j (x : ℝ × Complement K), x.1 ≤ l → η j x = six (An j x) (An j x)) ∧
          (∀ j (x : ℝ × Complement K), r ≤ x.1 → η j x = 0) ∧
          let value := fun j (x : ℝ × Complement K) =>
            ∑ i, w j i x.1 • valueRead K n (b j i).val x.2
          let curl := fun j (x : ℝ × Complement K) =>
            ∑ i, w j i x.1 •
              (let J := jetRead K n hn (b j i).val x.2
               (WithLp.toLp 2 ![J (1,2) - J (2,1), J (2,0) - J (0,2),
                 J (0,1) - J (1,0)] : V))
          (∀ j, AEStronglyMeasurable (value j) ν ∧ AEStronglyMeasurable (curl j) ν) ∧
          (∀ j, ∀ᵐ x ∂ν,
            η j x = six (d x.1 • An j x - (σ * χ' x.1) • value j x) (d x.1 • An j x) ∧
            E j x = χ' x.1 • (An j x - curl j x)) := spatially_compact_axial_cuts_read_the_same_values_and_curls

end KnotHolonomy.ProofExecution20261113.OriginalSpatiallyCompactAxialCutsReadTheSameValuesAndCurls
