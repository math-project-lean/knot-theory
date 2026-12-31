import KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasCutBoxesHaveTheirActualCommonInternalFaces

noncomputable section

open Set Filter MeasureTheory Function Manifold
open scoped Topology ContDiff BigOperators Manifold Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalProductCollarBoxesSupplyTheirActualCommonFaceRefinement

universe u
open OriginalPhysicalAtlasCutBoxesHaveTheirActualCommonInternalFaces
open OriginalPhysicalAtlasCutBoxesHaveTheirActualVanishingOuterFaces
open OriginalPhysicalAtlasCutBoxesSupplyTheirActualRelativeStokes
open OriginalPhysicalAtlasPartitionSuppliesItsActualRelativeBoundary

/-- The same oriented product face, in the original common tangential coordinates.
No assertion about reparametrization by an arbitrary atlas coordinate change. -/
def ActualProductCollarFace {X M : Type*} [TopologicalSpace M]
    (φ₀ φ₁ : X → M) (D₀ D₁ : Set X) (t₀ t₁ : Bool) (f₀ f₁ : X → ℝ) : Prop :=
  D₀ = D₁ ∧ EqOn φ₀ φ₁ D₀ ∧ t₀ = !t₁ ∧
    ∃ τ : M → ℝ, EqOn f₀ (τ ∘ φ₀) D₀ ∧ EqOn f₁ (τ ∘ φ₁) D₁

/-- Genuine common intersections after first-hit disjointification, indexed by
both atlas labels. The chosen charts actually contain their physical point. -/
private theorem physical_cover_refinement {X M : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace M]
    {n m : ℕ} {D : Set X} {φ₀ φ₁ : X → M}
    (U : Fin n → Set M) (V : Fin m → Set M)
    (hD : MeasurableSet D) (hφ₀ : ContinuousOn φ₀ D) (hφ₁ : ContinuousOn φ₁ D)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ j, IsOpen (V j))
    (hCoverU : MapsTo φ₀ D (⋃ i, U i)) (hCoverV : MapsTo φ₁ D (⋃ j, V j)) :
    ∃ (P : Fin n × Fin m → Set X),
      (∀ ij, MeasurableSet (P ij)) ∧ Pairwise (Disjoint on P) ∧ D = ⋃ ij, P ij ∧
      ∀ ij, P ij ⊆ D ∩ φ₀ ⁻¹' U ij.1 ∩ φ₁ ⁻¹' V ij.2 := by
  classical
  let A := fun i => D ∩ φ₀ ⁻¹' U i
  let B := fun j => D ∩ φ₁ ⁻¹' V j
  have pull_meas {φ : X → M} (hφ : ContinuousOn φ D) {W : Set M}
      (hw : IsOpen W) : MeasurableSet (D ∩ φ ⁻¹' W) := by
    obtain ⟨Z, hZ, hEq⟩ := continuousOn_iff'.1 hφ W hw
    rw [inter_comm, hEq]
    exact hZ.measurableSet.inter hD
  have disj_meas {k : ℕ} (G : Fin k → Set X) (hG : ∀ i, MeasurableSet (G i))
      (i : Fin k) : MeasurableSet (disjointed G i) := by
    rw [disjointed_eq_inter_compl]
    exact (hG i).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hG j).compl)
  let P (ij : Fin n × Fin m) := disjointed A ij.1 ∩ disjointed B ij.2
  have hsub (ij : Fin n × Fin m) :
      P ij ⊆ D ∩ φ₀ ⁻¹' U ij.1 ∩ φ₁ ⁻¹' V ij.2 := by
    intro x hx
    exact ⟨disjointed_subset A _ hx.1, (disjointed_subset B _ hx.2).2⟩
  refine ⟨P, fun ij => (disj_meas A (fun i => pull_meas hφ₀ (hU i)) ij.1).inter
    (disj_meas B (fun j => pull_meas hφ₁ (hV j)) ij.2), ?_, ?_, hsub⟩
  · intro ij kl hne
    by_cases h : ij.1 = kl.1
    · have h₂ : ij.2 ≠ kl.2 := fun h₂ => hne (Prod.ext h h₂)
      exact (disjoint_disjointed B h₂).mono inter_subset_right inter_subset_right
    · exact (disjoint_disjointed A h).mono inter_subset_left inter_subset_left
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hCoverU hx)
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hCoverV hx)
      have hxA : x ∈ ⋃ k, disjointed A k := by
        rw [iUnion_disjointed]
        exact mem_iUnion.2 ⟨i, hx, hi⟩
      have hxB : x ∈ ⋃ k, disjointed B k := by
        rw [iUnion_disjointed]
        exact mem_iUnion.2 ⟨j, hx, hj⟩
      obtain ⟨i', hi'⟩ := mem_iUnion.1 hxA
      obtain ⟨j', hj'⟩ := mem_iUnion.1 hxB
      exact mem_iUnion.2 ⟨(i', j'), hi', hj'⟩
    · intro hx
      obtain ⟨ij, hij⟩ := mem_iUnion.1 hx
      exact (hsub ij hij).1.1

/-- Same coordinate volume on the two actual sides, not two possibly different
Lebesgue measures related by an arbitrary rechart. -/
theorem the_actual_product_face_supplies_its_physical_common_subdivision
    {X : Type} {M : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [T2Space X] [TopologicalSpace M] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {n m : ℕ} {D₀ D₁ : Set X} {φ₀ φ₁ : X → M} {t₀ t₁ : Bool} {f₀ f₁ : X → ℝ}
    (U : Fin n → Set M) (V : Fin m → Set M)
    (hD : IsCompact D₀) (hφ₀ : ContinuousOn φ₀ D₀) (hφ₁ : ContinuousOn φ₁ D₁)
    (hf₀ : ContinuousOn f₀ D₀) (hf₁ : ContinuousOn f₁ D₁)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ j, IsOpen (V j))
    (hCoverU : MapsTo φ₀ D₀ (⋃ i, U i)) (hCoverV : MapsTo φ₁ D₁ (⋃ j, V j))
    (hFace : ActualProductCollarFace φ₀ φ₁ D₀ D₁ t₀ t₁ f₀ f₁) :
    ActualCommonFaceSubdivision μ D₀ D₁
      (fun z => if t₀ then f₀ z else -f₀ z) (fun z => if t₁ then f₁ z else -f₁ z) := by
  classical
  obtain ⟨rfl, hSame, hSign, τ, hτ₀, hτ₁⟩ := hFace
  let g₀ := fun z => if t₀ then f₀ z else -f₀ z
  let g₁ := fun z => if t₁ then f₁ z else -f₁ z
  have hInt₀ : IntegrableOn g₀ D₀ μ := by
    cases t₀
    · exact hf₀.neg.integrableOn_compact hD
    · exact hf₀.integrableOn_compact hD
  have hInt₁ : IntegrableOn g₁ D₀ μ := by
    cases t₁
    · exact hf₁.neg.integrableOn_compact hD
    · exact hf₁.integrableOn_compact hD
  obtain ⟨P, hP, hSeparate, hUnion, hPhys⟩ :=
    physical_cover_refinement U V hD.isClosed.measurableSet hφ₀ hφ₁ hU hV hCoverU hCoverV
  let enum := (Fintype.equivFin (Fin n × Fin m)).symm
  let Q := fun j => P (enum j)
  have hUnionQ : D₀ = ⋃ j, Q j := by
    rw [hUnion]
    exact (enum.surjective.iUnion_comp P).symm
  have hSplit : μ.restrict D₀ = Measure.sum (fun j => μ.restrict (Q j)) := by
    rw [hUnionQ]
    exact Measure.restrict_iUnion (fun _ _ h => hSeparate (enum.injective.ne h))
      (fun j => hP (enum j))
  have hQsub (j : Fin (Fintype.card (Fin n × Fin m))) : Q j ⊆ D₀ :=
    fun _ hz => (hPhys (enum j) hz).1.1
  refine ⟨_, fun j => μ.restrict (Q j), Q, Q, fun _ => id, fun _ => id, hSplit, hSplit,
    fun _ => ⟨measurable_id, Measure.map_id⟩, fun _ => ⟨measurable_id, Measure.map_id⟩,
    fun j => ⟨hInt₀.mono_set (hQsub j), hInt₁.mono_set (hQsub j)⟩, ?_⟩
  intro j
  filter_upwards [ae_restrict_mem (hP (enum j))] with z hz
  have hDz := hQsub j hz
  have hEq : f₀ z = f₁ z := by
    rw [hτ₀ hDz, hτ₁ hDz, Function.comp_apply, Function.comp_apply, hSame hDz]
  cases t₁ <;> simp [hSign, hEq]

/-- Tangential coordinates of the exact lower/upper box face. -/
def boxFacePoint {n : ℕ} (lo hi : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (t : Bool) (z : Fin n → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm
    (i.insertNth (if t then hi i else lo i) z)

private theorem continuous_boxFacePoint {n : ℕ} (lo hi : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (t : Bool) : Continuous (boxFacePoint lo hi i t) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm.continuous.comp
  apply continuous_pi
  intro j
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simpa only [Fin.insertNth_apply_same] using
      (continuous_const : Continuous (fun _ : Fin n → ℝ => if t then hi i else lo i))
  · simpa only [Fin.insertNth_apply_succAbove] using (continuous_apply k : Continuous fun z : Fin n → ℝ => z k)

/-- Use the original face labelling and both actual charts. Only interior pairs
are changed; the original charge, cut, and marked outer faces are retained. -/
def OrientedPartFaceReadInProductCollars {ι X : Type} {M : Type u} [Fintype ι] [TopologicalSpace M]
    {d nParts nFaces : ℕ} (cells paired outside : Fin nParts → ℕ)
    (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
    (T : Fin nFaces → ℝ) (charge : ι → ℤ)
    (face : ∀ p, Fin (cells p) → Fin d → Bool → ℝ)
    (marked : ∀ p, Fin (cells p) → Fin d → Bool → Prop)
    (domain : ∀ p, Fin (cells p) → Fin d → Bool → Set X)
    (trace : ∀ p, Fin (cells p) → Fin d → Bool → X → ℝ)
    (position : ∀ p, Fin (cells p) → Fin d → Bool → X → M) : Prop :=
  ∀ p, ∃ (faces : (Fin (cells p) × Fin d × Bool) ≃
      (Fin (paired p) × Bool) ⊕
      ({b : ι // part b = p} ⊕
        ({f : Fin nFaces // left f = p} ⊕
          ({f : Fin nFaces // right f = p} ⊕ Fin (outside p))))),
    (∀ j : Fin (paired p),
      let x := faces.symm (.inl (j, true))
      let y := faces.symm (.inl (j, false))
      ActualProductCollarFace (position p x.1 x.2.1 x.2.2) (position p y.1 y.2.1 y.2.2)
        (domain p x.1 x.2.1 x.2.2) (domain p y.1 y.2.1 y.2.2) x.2.2 y.2.2
        (trace p x.1 x.2.1 x.2.2) (trace p y.1 y.2.1 y.2.2)) ∧
    ∀ x : Fin (cells p) × Fin d × Bool,
      match faces x with
      | .inl _ => True
      | .inr (.inl b) => (if x.2.2 then face p x.1 x.2.1 true else -face p x.1 x.2.1 false) =
        (charge b.1 : ℝ)
      | .inr (.inr (.inl f)) => (if x.2.2 then face p x.1 x.2.1 true else -face p x.1 x.2.1 false) = T f.1
      | .inr (.inr (.inr (.inl f))) => (if x.2.2 then face p x.1 x.2.1 true else -face p x.1 x.2.1 false) = -T f.1
      | .inr (.inr (.inr (.inr _))) => marked p x.1 x.2.1 x.2.2

private theorem common_subdivisions_of_actual_product_collars
    {ι X I : Type} {M : Type u} [Fintype ι] [Fintype I] [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] [TopologicalSpace M]
    {d nParts nFaces : ℕ} {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {cells paired outside : Fin nParts → ℕ}
    {left right : Fin nFaces → Fin nParts} {part : ι → Fin nParts}
    {T : Fin nFaces → ℝ} {charge : ι → ℤ}
    {face : ∀ p, Fin (cells p) → Fin d → Bool → ℝ}
    {marked : ∀ p, Fin (cells p) → Fin d → Bool → Prop}
    {domain : ∀ p, Fin (cells p) → Fin d → Bool → Set X}
    {trace : ∀ p, Fin (cells p) → Fin d → Bool → X → ℝ}
    {position : ∀ p, Fin (cells p) → Fin d → Bool → X → M}
    (W : Set M) (cover : I → Set M)
    (ord₀ ord₁ : Fin (Fintype.card I) ≃ I)
    (hOpen : ∀ j, IsOpen (cover j)) (hCover : W ⊆ ⋃ j, cover j)
    (hDomain : ∀ p c i t, IsCompact (domain p c i t))
    (hAt : ∀ p c i t, ContinuousOn (position p c i t) (domain p c i t))
    (hW : ∀ p c i t, MapsTo (position p c i t) (domain p c i t) W)
    (hTrace : ∀ p c i t, ContinuousOn (trace p c i t) (domain p c i t))
    (hRead : OrientedPartFaceReadInProductCollars cells paired outside left right part
      T charge face marked domain trace position) :
    OrientedPartFaceReadWithCommonSubdivisions μ cells paired outside left right part
      T charge face marked domain trace := by
  intro p
  obtain ⟨faces, hShared, hOther⟩ := hRead p
  refine ⟨faces, ?_, hOther⟩
  intro j
  let x := faces.symm (.inl (j, true))
  let y := faces.symm (.inl (j, false))
  have hU : W ⊆ ⋃ i, cover (ord₀ i) := by simpa only [ord₀.surjective.iUnion_comp cover] using hCover
  have hV : W ⊆ ⋃ i, cover (ord₁ i) := by simpa only [ord₁.surjective.iUnion_comp cover] using hCover
  have r := the_actual_product_face_supplies_its_physical_common_subdivision
      (μ := μ) (cover ∘ ord₀) (cover ∘ ord₁)
      (hDomain p x.1 x.2.1 x.2.2)
      (hAt p x.1 x.2.1 x.2.2) (hAt p y.1 y.2.1 y.2.2)
      (hTrace p x.1 x.2.1 x.2.2) (hTrace p y.1 y.2.1 y.2.2)
      (fun i => hOpen (ord₀ i)) (fun i => hOpen (ord₁ i))
      (fun _ hz => hU (hW p x.1 x.2.1 x.2.2 hz)) (fun _ hz => hV (hW p y.1 y.2.1 y.2.2 hz)) (hShared j)
  have hX : (fun z => if x.2.2 then trace p x.1 x.2.1 true z else -trace p x.1 x.2.1 false z) =
      (fun z => if x.2.2 then trace p x.1 x.2.1 x.2.2 z else -trace p x.1 x.2.1 x.2.2 z) := by
    funext z
    cases x.2.2 <;> simp
  have hY : (fun z => if y.2.2 then trace p y.1 y.2.1 true z else -trace p y.1 y.2.1 false z) =
      (fun z => if y.2.2 then trace p y.1 y.2.1 y.2.2 z else -trace p y.1 y.2.1 y.2.2 z) := by
    funext z
    cases y.2.2 <;> simp
  change ActualCommonFaceSubdivision μ
    (domain p x.1 x.2.1 x.2.2) (domain p y.1 y.2.1 y.2.2)
    (fun z => if x.2.2 then trace p x.1 x.2.1 true z else -trace p x.1 x.2.1 false z)
    (fun z => if y.2.2 then trace p y.1 y.2.1 true z else -trace p y.1 y.2.1 false z)
  rw [hX, hY]
  exact r

set_option linter.unusedVariables false in
def ActualLocatedRankTwoBoxReadWithTrace (O : Set (EuclideanSpace ℝ (Fin 4)))
    (bulk : ℝ) (faceValue : Fin 4 → Bool → ℝ) (marked : Fin 4 → Bool → Prop)
    (domain : Fin 4 → Bool → Set (Fin 3 → ℝ))
    (trace : Fin 4 → Bool → (Fin 3 → ℝ) → ℝ) (lower upper : Fin 4 → ℝ) : Prop :=
  let E4 := EuclideanSpace ℝ (Fin 4);
  let K := Matrix (Fin 2) (Fin 2) ℂ;
  let OneForm := Fin 4 → E4 → K;
  let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
  let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
  let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
  let da := fun (A : OneForm) (i j : Fin 4) (x : E4) => d i (A j) x - d j (A i) x;
  let F := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
    da A i j x + A i x * A j x - A j x * A i x;
  let cyc := fun (C : OneForm) (Q : Fin 4 → Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
    C i x * Q j k x + C j x * Q k i x + C k x * Q i j x;
  let sq := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
    A i x * A j x - A j x * A i x;
  let CS := fun (A : OneForm) (i j k : Fin 4) (x : E4) =>
    Matrix.trace (cyc A (da A) i j k x + (2 / 3 : ℂ) • cyc A (sq A) i j k x);
  let a := fun (A B : OneForm) (i : Fin 4) (x : E4) => A i x - B i x;
  let Da := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
    da (a A B) i j x + B i x * a A B j x - a A B j x * B i x
      - B j x * a A B i x + a A B i x * B j x;
  let T := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
    Matrix.trace (2 • cyc (a A B) (F B) i j k x +
      cyc (a A B) (Da A B) i j k x + (2 / 3 : ℂ) • cyc (a A B) (sq (a A B)) i j k x);
  let Q := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
    Matrix.trace (B i x * a A B j x - B j x * a A B i x);
  let dQ := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
    dc i (Q A B j k) x - dc j (Q A B i k) x + dc k (Q A B i j) x;
  let dT := fun (A B : OneForm) (x : E4) =>
    dc 0 (T A B 1 2 3) x - dc 1 (T A B 0 2 3) x + dc 2 (T A B 0 1 3) x - dc 3 (T A B 0 1 2) x;
  let wedge := fun (A : OneForm) (x : E4) => (2 : ℂ) * Matrix.trace
    (F A 0 1 x * F A 2 3 x - F A 0 2 x * F A 1 3 x + F A 0 3 x * F A 1 2 x);
  let coord : E4 ≃L[ℝ] (Fin 4 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ);
  let flux := fun (A B : OneForm) (i : Fin 4) (x : E4) =>
    (![T A B 1 2 3 x, -T A B 0 2 3 x, T A B 0 1 3 x, -T A B 0 1 2 x] : Fin 4 → ℂ) i;
  let normChar := fun z : ℂ => z.re / (8 * Real.pi ^ 2);
  let c4 := fun (A : OneForm) (x : E4) => normChar (wedge A x);
  let weightedFace := fun (A B : OneForm) (χ : E4 → ℝ)
      (a b : Fin 4 → ℝ) (i : Fin 4) (r : ℝ) =>
    ∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      (χ (coord.symm (i.insertNth r z))) *
        normChar (flux A B i (coord.symm (i.insertNth r z)));
  let correction := fun (A B : OneForm) (χ : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderiv ℝ χ x (b i) * normChar (flux A B i x);
  ∃ (A B : OneForm),
    (∀ i, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) ∧
    lower ≤ upper ∧ coord.symm '' Icc lower upper ⊆ O ∧
    bulk = (∫ z in Icc lower upper, (fun x => c4 A x - c4 B x) (coord.symm z)) ∧
    (∀ i t, faceValue i t =
       ∫ z in Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove),
        (fun x => normChar (flux A B i x)) (coord.symm (i.insertNth (if t then upper i else lower i) z))) ∧
    (∀ i t, domain i t = Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove)) ∧
    (∀ i t, EqOn (trace i t) (fun z => normChar (flux A B i (coord.symm (i.insertNth (if t then upper i else lower i) z)))) (domain i t)) ∧
    ∀ i t, marked i t → ∀ z ∈ Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove),
        ∀ j, A j (coord.symm (i.insertNth (if t then upper i else lower i) z)) =
          B j (coord.symm (i.insertNth (if t then upper i else lower i) z))

set_option linter.unusedVariables false in
def ActualLocatedOrderedLineBoxReadWithTrace (O : Set (EuclideanSpace ℝ (Fin 2)))
    (bulk : ℝ) (faceValue : Fin 2 → Bool → ℝ) (marked : Fin 2 → Bool → Prop)
    (domain : Fin 2 → Bool → Set (Fin 1 → ℝ))
    (trace : Fin 2 → Bool → (Fin 1 → ℝ) → ℝ) (lower upper : Fin 2 → ℝ) : Prop :=
  let E2 := EuclideanSpace ℝ (Fin 2)
  let coord : E2 ≃L[ℝ] (Fin 2 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  let OneForm := Fin 2 → E2 → ℂ
  let e := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : E2)
  let d := fun (i : Fin 2) (f : E2 → ℂ) (x : E2) => fderiv ℝ f x (e i)
  let curv := fun (A : OneForm) (x : E2) => d 0 (A 1) x - d 1 (A 0) x
  let firstChern := fun z : ℂ => (Complex.I * z).re / (2 * Real.pi)
  let relative := fun (A B : OneForm) (i : Fin 2) (x : E2) => firstChern (A i x - B i x)
  let flux := fun (A B : OneForm) (i : Fin 2) (x : E2) =>
    (![relative A B 1 x, -relative A B 0 x] : Fin 2 → ℝ) i
  let weightedFace := fun (A B : OneForm) (χ : E2 → ℝ)
      (a b : Fin 2 → ℝ) (i : Fin 2) (r : ℝ) =>
    ∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      χ (coord.symm (i.insertNth r z)) * flux A B i (coord.symm (i.insertNth r z))
  let correction := fun (A B : OneForm) (χ : E2 → ℝ) (x : E2) =>
    ∑ i : Fin 2, fderiv ℝ χ x (e i) * flux A B i x
  ∃ (A B : OneForm),
    (∀ i, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) ∧
    lower ≤ upper ∧ coord.symm '' Icc lower upper ⊆ O ∧
    bulk = (∫ z in Icc lower upper, (fun x => firstChern (curv A x) - firstChern (curv B x)) (coord.symm z)) ∧
    (∀ i t, faceValue i t =
       ∫ z in Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove),
        (fun x => flux A B i x) (coord.symm (i.insertNth (if t then upper i else lower i) z))) ∧
    (∀ i t, domain i t = Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove)) ∧
    (∀ i t, EqOn (trace i t) (fun z => flux A B i (coord.symm (i.insertNth (if t then upper i else lower i) z))) (domain i t)) ∧
    ∀ i t, marked i t → ∀ z ∈ Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove),
        ∀ j, A j (coord.symm (i.insertNth (if t then upper i else lower i) z)) =
          B j (coord.symm (i.insertNth (if t then upper i else lower i) z))

set_option linter.unusedVariables false in
def ExpectedWholeB2734 : Prop :=
  let E := EuclideanSpace ℝ (Fin 4)
  let E2 := EuclideanSpace ℝ (Fin 2)
  let A := ASDAdjoint.AdjointModel
  let V := SU2Model
  let Op := V →L[ℂ] V
  let Mat := Matrix (Fin 2) (Fin 2) ℂ
  let b := fun j : Fin 2 => (EuclideanSpace.single j (1 : ℂ) : V)
  let toOp : A → Op := ASDAdjoint.AdjointFiber.toEnd V
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0
  let SU := fun (g : Op) =>
    (∀ v w : V, inner ℂ (g v) (g w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (g v) (g w) = twoDet v w
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (I : Type) [Fintype I],
    ∀ (physicalCore : Set M) (physicalCover : I → Set M) (fromChart : I → E → M),
    IsCompact physicalCore → (∀ j, IsOpen (physicalCover j)) →
    physicalCore ⊆ ⋃ j, physicalCover j →
    ∀
    (K U Z F : I → Set E) (retract : I → E → E) (log : I → E → A)
    (cartan : I → A →L[ℝ] A) (χ η : I → E → ℝ)
    (overlap : I → I → Set E) (rechart : I → I → E → E)
    (changeFrame : I → I → E → A →L[ℝ] A)
    (radius ε : ℝ)
    (original : I → E → Op) (c firstLine : I → Op)
    (frame frameInv : I → I → E → Op)
    (Oaxis : I → Set E2) (axisEmbed : I → E2 → E),
    (∀ i, IsOpen (Oaxis i) ∧ MapsTo (axisEmbed i) (Oaxis i) (Z i) ∧
      ContDiffOn ℝ ∞ (axisEmbed i) (Oaxis i)) →
    (∀ i, ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (fromChart i) (U i)) →
    (∀ i x, x ∈ K i → fromChart i x ∈ physicalCore) →
    (∀ i j x, x ∈ U i → fromChart i x ∈ physicalCover j → x ∈ overlap i j) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      fromChart j (rechart i j x) = fromChart i x) →
    (∀ i, IsCompact (K i) ∧ IsOpen (U i) ∧ K i ⊆ U i ∧ Z i ⊆ K i ∧ F i ⊆ K i) →
    (∀ i, ContinuousOn (log i) (U i) ∧ ContDiff ℝ ∞ (retract i) ∧
      ContDiff ℝ ∞ (χ i) ∧ ContDiff ℝ ∞ (η i)) →
    (∀ i z, z ∈ Z i → retract i z = z ∧ χ i z = 1) →
    (∀ i x, x ∈ K i → χ i x ≠ 0 → retract i x ∈ Z i) →
    (∀ i x, x ∈ K i → 0 ≤ χ i x ∧ χ i x ≤ 1 ∧ 0 ≤ η i x ∧ η i x ≤ 1) →
    (∀ i x, x ∈ F i → η i x = 0) →
    (∀ i x, x ∈ K i → η i x • log i x = log i x) →
    (∀ i a, cartan i (cartan i a) = cartan i a) →
    (∀ i z, z ∈ Z i → cartan i (log i z) = log i z) →
    (∀ i j, IsOpen (overlap i j) ∧ ContDiffOn ℝ ∞ (rechart i j) (overlap i j) ∧
      ContDiffOn ℝ ∞ (changeFrame i j) (overlap i j)) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      rechart i j x ∈ K j ∧
      changeFrame i j x (log j (rechart i j x)) = log i x ∧
      ∀ a : A, ‖changeFrame i j x a‖ = ‖a‖) →
    (∀ i j k x, x ∈ K i → x ∈ overlap i j → fromChart i x ∈ physicalCover k →
      rechart j k (rechart i j x) = rechart i k x ∧
      (changeFrame i j x).comp (changeFrame j k (rechart i j x)) = changeFrame i k x) →
    (∀ i j z, z ∈ Z i → fromChart i z ∈ physicalCover j → rechart i j z ∈ Z j ∧
      ∀ a : A, cartan i (changeFrame i j z a) = changeFrame i j z (cartan j a)) →
    (∀ i j x, x ∈ F i → fromChart i x ∈ physicalCover j → rechart i j x ∈ F j) →
    0 < ε → ε ≤ radius / 2 → (∀ i x, x ∈ K i → ‖log i x‖ ≤ radius / 2) →
    (∀ i v, firstLine i v = EuclideanSpace.single (0 : Fin 2) (v 0)) →
    (∀ i a, cartan i a = a → Commute (firstLine i) (toOp a)) →
    (∀ i, SU (c i) ∧ Commute (firstLine i) (c i)) →
    (∀ i x, x ∈ K i → original i x = c i * NormedSpace.exp (toOp (log i x))) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      SU (frame i j x) ∧ frame i j x * frameInv i j x = 1 ∧
      frameInv i j x * frame i j x = 1 ∧
      SemiconjBy (frame i j x) (c j) (c i) ∧
      ∀ a, SemiconjBy (frame i j x) (toOp a) (toOp (changeFrame i j x a))) →
    ∃ (ρ : SmoothPartitionOfUnity I (𝓘(ℝ, E)) M physicalCore)
      (localSmooth smooth : I → E → A),
      ρ.IsSubordinate physicalCover ∧
      let weight := fun i j x => ρ j (fromChart i x)
      (∀ i j, ContDiffOn ℝ ∞ (weight i j) (U i) ∧
        tsupport (weight i j) ∩ U i ⊆ overlap i j) ∧
      (∀ i x, x ∈ K i → (∀ j, 0 ≤ weight i j x) ∧ (∑ j : I, weight i j x) = 1) ∧
      (∀ i j k x, x ∈ K i → x ∈ overlap i j →
        weight i k x = weight j k (rechart i j x)) ∧
      (∀ i x, x ∈ U i → fromChart i x ∈ interior physicalCore →
        (∑ j : I, fderiv ℝ (weight i j) x) = 0) ∧
      (∀ i, ContDiff ℝ ∞ (localSmooth i)) ∧
      (∀ i x, smooth i x =
        ∑ j : I, weight i j x • changeFrame i j x (localSmooth j (rechart i j x))) ∧
      (∀ i, ContDiffOn ℝ ∞ (smooth i) (U i)) ∧
      (∀ i x, x ∈ K i → ‖smooth i x - log i x‖ < ε) ∧
      let path := fun i (p : ℝ × E) => (1 - p.1) • log i p.2 + p.1 • smooth i p.2
      let H := fun i (p : ℝ × E) => c i * NormedSpace.exp (toOp (path i p))
      let smoothGauge := fun i x => c i * NormedSpace.exp (toOp (smooth i x))
      (∀ i, ContDiffOn ℝ ∞ (smoothGauge i) (U i)) ∧
      (∀ i, ContinuousOn (H i) (Icc (0 : ℝ) 1 ×ˢ K i)) ∧
      (∀ i x, x ∈ K i → H i (0, x) = original i x ∧ H i (1, x) = smoothGauge i x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ K i → SU (H i (t,x)) ∧ ‖path i (t,x)‖ < radius) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j x, x ∈ K i → x ∈ overlap i j →
        H i (t,x) = frame i j x * H j (t,rechart i j x) * frameInv i j x) ∧
      (∀ i j x, x ∈ K i → x ∈ overlap i j →
        smoothGauge i x = frame i j x * smoothGauge j (rechart i j x) * frameInv i j x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i z, z ∈ Z i →
        Commute (firstLine i) (H i (t,z)) ∧
        ∀ v : V, H i (t,z) (EuclideanSpace.single (0 : Fin 2) (v 0)) =
          EuclideanSpace.single (0 : Fin 2) ((H i (t,z)) v 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ F i → H i (t,x) = c i) ∧
      (∀ i x, SU (smoothGauge i x)) ∧
      ∃ (matrix : Op →L[ℝ] Mat) (axisPhase : I → E2 → Circle),
        (∀ f i j, matrix f i j = f (b j) i) ∧
        matrix 1 = 1 ∧ (∀ f g : Op, matrix (f * g) = matrix f * matrix g) ∧
        let g := fun i x => matrix (smoothGauge i x)
        let h := fun i x => (g i x)ᴴ
        (∀ i, ContDiffOn ℝ ∞ (g i) (U i) ∧ ContDiffOn ℝ ∞ (h i) (U i) ∧
          ∀ x ∈ U i, g i x * h i x = 1 ∧ h i x * g i x = 1 ∧ (g i x).det = 1) ∧
        (∀ i j x, x ∈ K i → x ∈ overlap i j →
          g i x = matrix (frame i j x) * g j (rechart i j x) * matrix (frameInv i j x)) ∧
        (∀ i x, x ∈ F i → g i x = matrix (c i)) ∧
        (∀ i, ContDiffOn ℝ ∞ (fun z => (axisPhase i z : ℂ)) (Oaxis i) ∧
          (∀ z ∈ Oaxis i,
            (axisPhase i z : ℂ) = g i (axisEmbed i z) 0 0 ∧
            g i (axisEmbed i z) = Matrix.diagonal ![(axisPhase i z : ℂ), (axisPhase i z : ℂ)⁻¹]) ∧
          (∀ z ∈ Oaxis i, ∀ w : E2, fderiv ℝ (fun y => (axisPhase i y : ℂ)) z w =
            fderiv ℝ (fun y => g i (axisEmbed i y) 0 0) z w) ∧
          ∀ z ∈ Oaxis i, axisEmbed i z ∈ F i → (axisPhase i z : ℂ) = matrix (c i) 0 0) ∧
        let gauge4 := g
        let inverse4 := h
        let gauge2 := axisPhase
        (
            let E4 := EuclideanSpace ℝ (Fin 4);
            let K := Matrix (Fin 2) (Fin 2) ℂ;
            let OneForm := Fin 4 → E4 → K;
            let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
            let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
            let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
            let da := fun (A : OneForm) (i j : Fin 4) (x : E4) => d i (A j) x - d j (A i) x;
            let F := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
              da A i j x + A i x * A j x - A j x * A i x;
            let cyc := fun (C : OneForm) (Q : Fin 4 → Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
              C i x * Q j k x + C j x * Q k i x + C k x * Q i j x;
            let sq := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
              A i x * A j x - A j x * A i x;
            let CS := fun (A : OneForm) (i j k : Fin 4) (x : E4) =>
              Matrix.trace (cyc A (da A) i j k x + (2 / 3 : ℂ) • cyc A (sq A) i j k x);
            let a := fun (A B : OneForm) (i : Fin 4) (x : E4) => A i x - B i x;
            let Da := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
              da (a A B) i j x + B i x * a A B j x - a A B j x * B i x
                - B j x * a A B i x + a A B i x * B j x;
            let T := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
              Matrix.trace (2 • cyc (a A B) (F B) i j k x +
                cyc (a A B) (Da A B) i j k x + (2 / 3 : ℂ) • cyc (a A B) (sq (a A B)) i j k x);
            let Q := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
              Matrix.trace (B i x * a A B j x - B j x * a A B i x);
            let dQ := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
              dc i (Q A B j k) x - dc j (Q A B i k) x + dc k (Q A B i j) x;
            let dT := fun (A B : OneForm) (x : E4) =>
              dc 0 (T A B 1 2 3) x - dc 1 (T A B 0 2 3) x + dc 2 (T A B 0 1 3) x - dc 3 (T A B 0 1 2) x;
            let wedge := fun (A : OneForm) (x : E4) => (2 : ℂ) * Matrix.trace
              (F A 0 1 x * F A 2 3 x - F A 0 2 x * F A 1 3 x + F A 0 3 x * F A 1 2 x);
            let E3 := EuclideanSpace ℝ (Fin 3);
            let e := fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : E3);
            let normChar := fun z : ℂ => z.re / (8 * Real.pi ^ 2);
            let density := fun (A B : OneForm) (x : E4) => normChar (wedge A x - wedge B x);
            ∃ form : OneForm → OneForm → E4 → E4 [⋀^Fin 3]→L[ℝ] ℂ,
              (∀ (A B : OneForm) (x : E4) (i j k : Fin 4), form A B x ![b i, b j, b k] = T A B i j k x) ∧
              ∀ (c : I) (V : Set E4) (q : E4 → E4) (A B Acommon Bcommon : OneForm) (χ η : E4 → ℝ),
                let O := U c
                let g := gauge4 c
                let h := inverse4 c
                IsOpen V → MapsTo q O V → ContDiffOn ℝ ∞ q O →
                (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
                (∀ i : Fin 4, ContDiffOn ℝ ∞ (Acommon i) V ∧ ContDiffOn ℝ ∞ (Bcommon i) V) →
                ContDiffOn ℝ ∞ χ V → ContDiffOn ℝ ∞ η V →
                let pull := fun (C : OneForm) (i : Fin 4) (x : E4) =>
                  ∑ j : Fin 4, (fderiv ℝ q x (b i)) j • C j (q x);
                let transform := fun (C : OneForm) (i : Fin 4) (x : E4) =>
                  g x * pull C i x * h x - d i g x * h x;
                let patch := fun (C D : OneForm) i x => (1 - χ x) • C i x + χ x • D i x;
                let patchSrc := fun (C D : OneForm) i x =>
                  (1 - χ (q x)) • transform C i x + χ (q x) • transform D i x;
                let A₀ := patch A Acommon;
                let B₀ := patch B Bcommon;
                let A' := patchSrc A Acommon;
                let B' := patchSrc B Bcommon;
                (∀ (C D : OneForm), patchSrc C D = transform (patch C D)) ∧
                (∀ x, χ (q x) = 1 → ∀ i, A' i x = transform Acommon i x ∧ B' i x = transform Bcommon i x) ∧
                (∀ x, χ (q x) = 0 → ∀ i, A' i x = transform A i x ∧ B' i x = transform B i x) ∧
                (∀ x ∈ O, density A' B' x = (LinearMap.det (fderiv ℝ q x).toLinearMap) * density A₀ B₀ (q x)) ∧
                (∀ x ∈ O, ∀ v : Fin 3 → E4,
                  η (q x) * normChar (form A' B' x v) =
                    η (q x) * normChar (form A₀ B₀ (q x) (fun i => fderiv ℝ q x (v i)))) ∧
                (∀ (D : Set E4) (sign : ℝ), MeasurableSet D → D ⊆ O → InjOn q D →
                  (sign = 1 ∨ sign = -1) →
                  (∀ x ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ q x).toLinearMap) →
                  (∫ x in D, η (q x) * density A' B' x) =
                    sign * (∫ y in q '' D, η y * density A₀ B₀ y)) ∧
                ∀ (U W : Set E3) (src dst : E3 → E4) (ψ : E3 → E3),
                  IsOpen U → IsOpen W → MapsTo src U O → MapsTo dst W V → MapsTo ψ U W →
                  ContDiffOn ℝ ∞ src U → ContDiffOn ℝ ∞ dst W → ContDiffOn ℝ ∞ ψ U →
                  EqOn (q ∘ src) (dst ∘ ψ) U →
                  let left := fun z : E3 => η (q (src z)) *
                    normChar (form A' B' (src z) (fun i => fderiv ℝ src z (e i)));
                  let right := fun z : E3 => η (dst z) *
                    normChar (form A₀ B₀ (dst z) (fun i => fderiv ℝ dst z (e i)));
                  (∀ z ∈ U, left z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * right (ψ z)) ∧
                  ∀ (D : Set E3) (sign : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
                    (sign = 1 ∨ sign = -1) →
                    (∀ z ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
                    (∫ z in D, left z) = sign * (∫ y in ψ '' D, right y)
        ) ∧ (
            let E2 := EuclideanSpace ℝ (Fin 2)
            let OneForm := Fin 2 → E2 → ℂ
            let e := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : E2)
            let d := fun (i : Fin 2) (f : E2 → ℂ) (x : E2) => fderiv ℝ f x (e i)
            let curv := fun (A : OneForm) (x : E2) => d 0 (A 1) x - d 1 (A 0) x
            let firstChern := fun z : ℂ => (Complex.I * z).re / (2 * Real.pi)
            let E1 := EuclideanSpace ℝ (Fin 1)
            let b := fun i : Fin 1 => (EuclideanSpace.single i (1 : ℝ) : E1)
            let density := fun (A B : OneForm) (x : E2) => firstChern (curv A x - curv B x)
            let rel := fun (A B : OneForm) (x : E2) (v : E2) =>
              firstChern (∑ i : Fin 2, (v i) • (A i x - B i x))
            ∀ (c : I) (V : Set E2) (q : E2 → E2) (A B Acommon Bcommon : OneForm) (χ η : E2 → ℝ),
              let O := Oaxis c
              let g := gauge2 c
              IsOpen V → MapsTo q O V → ContDiffOn ℝ ∞ q O →
              (∀ i : Fin 2, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
              (∀ i : Fin 2, ContDiffOn ℝ ∞ (Acommon i) V ∧ ContDiffOn ℝ ∞ (Bcommon i) V) →
              ContDiffOn ℝ ∞ χ V → ContDiffOn ℝ ∞ η V →
              let pull := fun (C : OneForm) (i : Fin 2) (x : E2) =>
                ∑ j : Fin 2, (fderiv ℝ q x (e i)) j • C j (q x)
              let transform := fun (C : OneForm) (i : Fin 2) (x : E2) =>
                (g x : ℂ) * pull C i x * (g x : ℂ)⁻¹ -
                  d i (fun y => (g y : ℂ)) x * (g x : ℂ)⁻¹
              let patch := fun (C D : OneForm) i x => (1 - χ x) • C i x + χ x • D i x
              let patchSrc := fun (C D : OneForm) i x =>
                (1 - χ (q x)) • transform C i x + χ (q x) • transform D i x
              let A₀ := patch A Acommon
              let B₀ := patch B Bcommon
              let A' := patchSrc A Acommon
              let B' := patchSrc B Bcommon
              (∀ (C D : OneForm), patchSrc C D = transform (patch C D)) ∧
              (∀ x, χ (q x) = 1 → ∀ i, A' i x = transform Acommon i x ∧ B' i x = transform Bcommon i x) ∧
              (∀ x, χ (q x) = 0 → ∀ i, A' i x = transform A i x ∧ B' i x = transform B i x) ∧
              (∀ x ∈ O, density A' B' x = LinearMap.det (fderiv ℝ q x).toLinearMap * density A₀ B₀ (q x)) ∧
              (∀ x ∈ O, ∀ v : E2,
                η (q x) * rel A' B' x v = η (q x) * rel A₀ B₀ (q x) (fderiv ℝ q x v)) ∧
              (∀ (D : Set E2) (sign : ℝ), MeasurableSet D → D ⊆ O → InjOn q D →
                (sign = 1 ∨ sign = -1) →
                (∀ x ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ q x).toLinearMap) →
                (∫ x in D, η (q x) * density A' B' x) =
                  sign * (∫ y in q '' D, η y * density A₀ B₀ y)) ∧
              ∀ (U W : Set E1) (src dst : E1 → E2) (ψ : E1 → E1),
                IsOpen U → IsOpen W → MapsTo src U O → MapsTo dst W V → MapsTo ψ U W →
                ContDiffOn ℝ ∞ src U → ContDiffOn ℝ ∞ dst W → ContDiffOn ℝ ∞ ψ U →
                EqOn (q ∘ src) (dst ∘ ψ) U →
                let left := fun z : E1 => η (q (src z)) * rel A' B' (src z) (fderiv ℝ src z (b 0))
                let right := fun z : E1 => η (dst z) * rel A₀ B₀ (dst z) (fderiv ℝ dst z (b 0))
                (∀ z ∈ U, left z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * right (ψ z)) ∧
                ∀ (D : Set E1) (sign : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
                  (sign = 1 ∨ sign = -1) →
                  (∀ z ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
                  (∫ z in D, left z) = sign * (∫ y in ψ '' D, right y)
        ) ∧
        (∀ (c : I) (O : Set E), IsOpen O → O ⊆ K c →
          ActualRankTwoPartitionBoundary I O (weight c)) ∧
        (∀ c : I,
          ActualOrderedLinePartitionBoundary I (Oaxis c) (fun j => weight c j ∘ axisEmbed c)) ∧
        (∀ (ι : Type) [Fintype ι] (nParts nFaces : ℕ)
          (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
          (T₃ T₁ : Fin nFaces → ℝ) (k m : ι → ℤ)
          (kb kr mb mr : Fin nParts → ℤ)
          (cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ : Fin nParts → ℕ)
          (chart₄ : ∀ p, Fin (cells₄ p) → I) (chart₂ : ∀ p, Fin (cells₂ p) → I)
          (O₄ : ∀ p, Fin (cells₄ p) → Set E)
          (bulk₄ : ∀ p, Fin (cells₄ p) → ℝ) (bulk₂ : ∀ p, Fin (cells₂ p) → ℝ)
          (face₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → ℝ)
          (face₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → ℝ),
          (∀ p c, IsOpen (O₄ p c) ∧ O₄ p c ⊆ K (chart₄ p c) ∧
            ActualRankTwoBoxRead (O₄ p c) (bulk₄ p c) (face₄ p c)) →
          (∀ p c, ActualOrderedLineBoxRead (Oaxis (chart₂ p c)) (bulk₂ p c) (face₂ p c)) →
          OrientedPartFaceRead cells₄ paired₄ outside₄ left right part T₃ k face₄ →
          OrientedPartFaceRead cells₂ paired₂ outside₂ left right part T₁ m face₂ →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) = ∑ c, bulk₄ p c) →
          (∀ p, (mb p : ℝ) - (mr p : ℝ) = ∑ c, bulk₂ p c) →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (k b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₃ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₃ f)) ∧
          (∀ p, (mb p : ℝ) - (mr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (m b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₁ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₁ f))) ∧
        (∀ (ι : Type) [Fintype ι] (nParts nFaces : ℕ)
          (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
          (T₃ T₁ : Fin nFaces → ℝ) (k m : ι → ℤ)
          (kb kr mb mr : Fin nParts → ℤ)
          (cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ : Fin nParts → ℕ)
          (chart₄ : ∀ p, Fin (cells₄ p) → I) (chart₂ : ∀ p, Fin (cells₂ p) → I)
          (O₄ : ∀ p, Fin (cells₄ p) → Set E)
          (bulk₄ : ∀ p, Fin (cells₄ p) → ℝ) (bulk₂ : ∀ p, Fin (cells₂ p) → ℝ)
          (face₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → ℝ)
          (face₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → ℝ)
          (marked₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Prop)
          (marked₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Prop),
          (∀ p c, IsOpen (O₄ p c) ∧ O₄ p c ⊆ K (chart₄ p c) ∧
            ActualRankTwoBoxReadWithOuterAgreement (O₄ p c) (bulk₄ p c) (face₄ p c) (marked₄ p c)) →
          (∀ p c, ActualOrderedLineBoxReadWithOuterAgreement (Oaxis (chart₂ p c)) (bulk₂ p c) (face₂ p c) (marked₂ p c)) →
          OrientedPartFaceReadWithOuterMarks cells₄ paired₄ outside₄ left right part T₃ k face₄ marked₄ →
          OrientedPartFaceReadWithOuterMarks cells₂ paired₂ outside₂ left right part T₁ m face₂ marked₂ →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) = ∑ c, bulk₄ p c) →
          (∀ p, (mb p : ℝ) - (mr p : ℝ) = ∑ c, bulk₂ p c) →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (k b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₃ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₃ f)) ∧
          (∀ p, (mb p : ℝ) - (mr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (m b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₁ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₁ f))) ∧
        (∀ (ι : Type) [Fintype ι] (nParts nFaces : ℕ)
          (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
          (T₃ T₁ : Fin nFaces → ℝ) (k m : ι → ℤ)
          (kb kr mb mr : Fin nParts → ℤ)
          (cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ : Fin nParts → ℕ)
          (chart₄ : ∀ p, Fin (cells₄ p) → I) (chart₂ : ∀ p, Fin (cells₂ p) → I)
          (O₄ : ∀ p, Fin (cells₄ p) → Set E)
          (bulk₄ : ∀ p, Fin (cells₄ p) → ℝ) (bulk₂ : ∀ p, Fin (cells₂ p) → ℝ)
          (face₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → ℝ)
          (face₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → ℝ)
          (marked₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Prop)
          (marked₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Prop)
          (domain₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Set (Fin 3 → ℝ))
          (domain₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Set (Fin 1 → ℝ))
          (trace₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → (Fin 3 → ℝ) → ℝ)
          (trace₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → (Fin 1 → ℝ) → ℝ),
          (∀ p c, IsOpen (O₄ p c) ∧ O₄ p c ⊆ K (chart₄ p c) ∧
            ActualRankTwoBoxReadWithTrace (O₄ p c) (bulk₄ p c) (face₄ p c) (marked₄ p c) (domain₄ p c) (trace₄ p c)) →
          (∀ p c, ActualOrderedLineBoxReadWithTrace (Oaxis (chart₂ p c)) (bulk₂ p c) (face₂ p c) (marked₂ p c) (domain₂ p c) (trace₂ p c)) →
          OrientedPartFaceReadWithCommonSubdivisions volume cells₄ paired₄ outside₄ left right part T₃ k face₄ marked₄ domain₄ trace₄ →
          OrientedPartFaceReadWithCommonSubdivisions volume cells₂ paired₂ outside₂ left right part T₁ m face₂ marked₂ domain₂ trace₂ →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) = ∑ c, bulk₄ p c) →
          (∀ p, (mb p : ℝ) - (mr p : ℝ) = ∑ c, bulk₂ p c) →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (k b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₃ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₃ f)) ∧
          (∀ p, (mb p : ℝ) - (mr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (m b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₁ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₁ f))) ∧
        (∀ (ι : Type) [Fintype ι] (nParts nFaces : ℕ)
          (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
          (T₃ T₁ : Fin nFaces → ℝ) (k m : ι → ℤ)
          (kb kr mb mr : Fin nParts → ℤ)
          (cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ : Fin nParts → ℕ)
          (ord₀ ord₁ : Fin (Fintype.card I) ≃ I)
          (lo₄ hi₄ : ∀ p, Fin (cells₄ p) → Fin 4 → ℝ)
          (lo₂ hi₂ : ∀ p, Fin (cells₂ p) → Fin 2 → ℝ)
          (chart₄ : ∀ p, Fin (cells₄ p) → I) (chart₂ : ∀ p, Fin (cells₂ p) → I)
          (O₄ : ∀ p, Fin (cells₄ p) → Set E)
          (bulk₄ : ∀ p, Fin (cells₄ p) → ℝ) (bulk₂ : ∀ p, Fin (cells₂ p) → ℝ)
          (face₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → ℝ)
          (face₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → ℝ)
          (marked₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Prop)
          (marked₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Prop)
          (domain₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Set (Fin 3 → ℝ))
          (domain₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Set (Fin 1 → ℝ))
          (trace₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → (Fin 3 → ℝ) → ℝ)
          (trace₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → (Fin 1 → ℝ) → ℝ),
          let position₄ := fun p c i t z => fromChart (chart₄ p c)
            (boxFacePoint (lo₄ p c) (hi₄ p c) i t z)
          let position₂ := fun p c i t z => fromChart (chart₂ p c) (axisEmbed (chart₂ p c)
            (boxFacePoint (lo₂ p c) (hi₂ p c) i t z))
          (∀ p c, IsOpen (O₄ p c) ∧ O₄ p c ⊆ K (chart₄ p c) ∧
            ActualLocatedRankTwoBoxReadWithTrace (O₄ p c) (bulk₄ p c) (face₄ p c) (marked₄ p c)
              (domain₄ p c) (trace₄ p c) (lo₄ p c) (hi₄ p c)) →
          (∀ p c, ActualLocatedOrderedLineBoxReadWithTrace (Oaxis (chart₂ p c)) (bulk₂ p c) (face₂ p c) (marked₂ p c)
              (domain₂ p c) (trace₂ p c) (lo₂ p c) (hi₂ p c)) →
          (∀ p c i t, ContinuousOn (trace₄ p c i t) (domain₄ p c i t)) →
          (∀ p c i t, ContinuousOn (trace₂ p c i t) (domain₂ p c i t)) →
          OrientedPartFaceReadInProductCollars cells₄ paired₄ outside₄ left right part T₃ k face₄ marked₄ domain₄ trace₄ position₄ →
          OrientedPartFaceReadInProductCollars cells₂ paired₂ outside₂ left right part T₁ m face₂ marked₂ domain₂ trace₂ position₂ →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) = ∑ c, bulk₄ p c) →
          (∀ p, (mb p : ℝ) - (mr p : ℝ) = ∑ c, bulk₂ p c) →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (k b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₃ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₃ f)) ∧
          (∀ p, (mb p : ℝ) - (mr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (m b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₁ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₁ f)))

private theorem boxFacePoint_mapsTo {n : ℕ} {lo hi : Fin (n + 1) → ℝ}
    {O : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOrder : lo ≤ hi)
    (hBox : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm ''
      Icc lo hi ⊆ O) (i : Fin (n + 1)) (t : Bool) :
    MapsTo (boxFacePoint lo hi i t) (Icc (lo ∘ i.succAbove) (hi ∘ i.succAbove)) O := by
  intro z hz
  apply hBox
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  · intro j
    refine i.succAboveCases ?_ (fun k => ?_) j
    · rw [Fin.insertNth_apply_same]
      cases t <;> simp [hOrder i]
    · rw [Fin.insertNth_apply_succAbove]
      exact hz.1 k
  · intro j
    refine i.succAboveCases ?_ (fun k => ?_) j
    · rw [Fin.insertNth_apply_same]
      cases t <;> simp [hOrder i]
    · rw [Fin.insertNth_apply_succAbove]
      exact hz.2 k

private theorem rank_two_read_and_original_face_maps
    {O : Set (EuclideanSpace ℝ (Fin 4))} {bulk : ℝ}
    {face : Fin 4 → Bool → ℝ} {marked : Fin 4 → Bool → Prop}
    {domain : Fin 4 → Bool → Set (Fin 3 → ℝ)} {trace : Fin 4 → Bool → (Fin 3 → ℝ) → ℝ}
    {lo hi : Fin 4 → ℝ} (hRead : ActualLocatedRankTwoBoxReadWithTrace O bulk face marked domain trace lo hi) :
    ActualRankTwoBoxReadWithTrace O bulk face marked domain trace ∧
    ∀ i t, IsCompact (domain i t) ∧ MapsTo (boxFacePoint lo hi i t) (domain i t) O := by
  delta ActualLocatedRankTwoBoxReadWithTrace at hRead
  delta ActualRankTwoBoxReadWithTrace
  obtain ⟨A, B, hSmooth, hOrder, hBox, hBulk, hFace, hDomain, hTrace, hAgree⟩ := hRead
  refine ⟨⟨A, B, lo, hi, hSmooth, hOrder, hBox, hBulk, hFace, hDomain, hTrace, hAgree⟩, ?_⟩
  intro i t
  rw [hDomain i t]
  exact ⟨isCompact_Icc, boxFacePoint_mapsTo hOrder hBox i t⟩

private theorem line_read_and_original_face_maps
    {O : Set (EuclideanSpace ℝ (Fin 2))} {bulk : ℝ}
    {face : Fin 2 → Bool → ℝ} {marked : Fin 2 → Bool → Prop}
    {domain : Fin 2 → Bool → Set (Fin 1 → ℝ)} {trace : Fin 2 → Bool → (Fin 1 → ℝ) → ℝ}
    {lo hi : Fin 2 → ℝ} (hRead : ActualLocatedOrderedLineBoxReadWithTrace O bulk face marked domain trace lo hi) :
    ActualOrderedLineBoxReadWithTrace O bulk face marked domain trace ∧
    ∀ i t, IsCompact (domain i t) ∧ MapsTo (boxFacePoint lo hi i t) (domain i t) O := by
  delta ActualLocatedOrderedLineBoxReadWithTrace at hRead
  delta ActualOrderedLineBoxReadWithTrace
  obtain ⟨A, B, hSmooth, hOrder, hBox, hBulk, hFace, hDomain, hTrace, hAgree⟩ := hRead
  refine ⟨⟨A, B, lo, hi, hSmooth, hOrder, hBox, hBulk, hFace, hDomain, hTrace, hAgree⟩, ?_⟩
  intro i t
  rw [hDomain i t]
  exact ⟨isCompact_Icc, boxFacePoint_mapsTo hOrder hBox i t⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem the_same_original_product_collar_boxes_supply_their_actual_common_face_refinement :
    ExpectedWholeB2734.{u} := by
  delta ExpectedWholeB2734
  intro E E2 A V Op Mat b toOp twoDet SU M _ _ _ _ _ I _ physicalCore physicalCover fromChart
    hCoreCompact hCoverOpen hCover K U Z F retract log cartan χ η overlap rechart changeFrame
    radius ε original c firstLine frame frameInv Oaxis axisEmbed hAxis
    hFrom hFromCore hIntoOverlap hPhysicalRead
    hSets hInputs hRetAxis hRetInto hRange hEtaZero hEtaLog hIdem hAxisLog
    hOverlap hRead hCocycle hAxisTransport hOuterTransport hε hεRadius hRadius
    hFirst hCartComm hSUc hOriginal hFrame
  obtain ⟨ρ, localSmooth, smooth, hSubordinate, hWeightSupport, hWeightSum, hWeightOverlap,
    hWeightDeriv, hLocalSmooth, hSmoothFormula, hSmooth, hApproximation,
    hSmoothGauge, hHomotopy, hEndpoints, hHomotopySU, hHomotopyOverlap, hGaugeOverlap,
    hHomotopyLine, hHomotopyOuter, hGaugeSU, matrix, axisPhase, hMatrix, hMatrixOne, hMatrixMul,
    hMatrixGauge, hMatrixOverlap, hMatrixOuter, hAxisPhase, hPatch4, hPatch2, hBox4, hBox2,
    hStokes, hStokesOuter, hStokesCommon⟩ :=
    the_same_physical_atlas_cut_boxes_have_their_actual_common_internal_faces.{u}
      M I physicalCore physicalCover fromChart hCoreCompact hCoverOpen hCover
      K U Z F retract log cartan χ η overlap rechart changeFrame
      radius ε original c firstLine frame frameInv Oaxis axisEmbed hAxis
      hFrom hFromCore hIntoOverlap hPhysicalRead
      hSets hInputs hRetAxis hRetInto hRange hEtaZero hEtaLog hIdem hAxisLog
      hOverlap hRead hCocycle hAxisTransport hOuterTransport hε hεRadius hRadius
      hFirst hCartComm hSUc hOriginal hFrame
  refine ⟨ρ, localSmooth, smooth, hSubordinate, hWeightSupport, hWeightSum, hWeightOverlap,
    hWeightDeriv, hLocalSmooth, hSmoothFormula, hSmooth, hApproximation,
    hSmoothGauge, hHomotopy, hEndpoints, hHomotopySU, hHomotopyOverlap, hGaugeOverlap,
    hHomotopyLine, hHomotopyOuter, hGaugeSU, matrix, axisPhase, hMatrix, hMatrixOne, hMatrixMul,
    hMatrixGauge, hMatrixOverlap, hMatrixOuter, hAxisPhase, hPatch4, hPatch2, hBox4, hBox2,
    hStokes, hStokesOuter, hStokesCommon, ?_⟩
  intro ι _ nParts nFaces left right part T₃ T₁ k m kb kr mb mr
    cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ ord₀ ord₁ lo₄ hi₄ lo₂ hi₂
    chart₄ chart₂ O₄ bulk₄ bulk₂ face₄ face₂ marked₄ marked₂ domain₄ domain₂ trace₄ trace₂
    position₄ position₂ hRankTwo hAxisRead hContinuous4 hContinuous2 hFaces4 hFaces2
    hRankTwoBulk hAxisBulk
  have hLoc4 (p : Fin nParts) (cell : Fin (cells₄ p)) :=
    rank_two_read_and_original_face_maps (hRankTwo p cell).2.2
  have hLoc2 (p : Fin nParts) (cell : Fin (cells₂ p)) :=
    line_read_and_original_face_maps (hAxisRead p cell)
  have hPoint4 p cell i t : MapsTo (boxFacePoint (lo₄ p cell) (hi₄ p cell) i t)
      (domain₄ p cell i t) (K (chart₄ p cell)) :=
    (hLoc4 p cell).2 i t |>.2.mono_right (hRankTwo p cell).2.1
  have hPoint2 p cell i t : MapsTo (axisEmbed (chart₂ p cell) ∘ boxFacePoint (lo₂ p cell) (hi₂ p cell) i t)
      (domain₂ p cell i t) (K (chart₂ p cell)) :=
    (((hAxis (chart₂ p cell)).2.1).mono_right ((hSets (chart₂ p cell)).2.2.2.1)).comp
      ((hLoc2 p cell).2 i t).2
  have hPhysical4 p cell i t : MapsTo (position₄ p cell i t) (domain₄ p cell i t) physicalCore :=
    fun _ hz => hFromCore (chart₄ p cell) _ (hPoint4 p cell i t hz)
  have hPhysical2 p cell i t : MapsTo (position₂ p cell i t) (domain₂ p cell i t) physicalCore :=
    fun _ hz => hFromCore (chart₂ p cell) _ (hPoint2 p cell i t hz)
  have hAt4 p cell i t : ContinuousOn (position₄ p cell i t) (domain₄ p cell i t) :=
    (hFrom (chart₄ p cell)).continuousOn.comp (continuous_boxFacePoint _ _ _ _).continuousOn
      ((hPoint4 p cell i t).mono_right (hSets (chart₄ p cell)).2.2.1)
  have hAt2 p cell i t : ContinuousOn (position₂ p cell i t) (domain₂ p cell i t) :=
    (hFrom (chart₂ p cell)).continuousOn.comp
      ((hAxis (chart₂ p cell)).2.2.continuousOn.comp
        (continuous_boxFacePoint _ _ _ _).continuousOn ((hLoc2 p cell).2 i t).2)
      ((hPoint2 p cell i t).mono_right (hSets (chart₂ p cell)).2.2.1)
  have hSub4 :=
    common_subdivisions_of_actual_product_collars (μ := volume) physicalCore physicalCover ord₀ ord₁
      hCoverOpen hCover (fun p c i t => ((hLoc4 p c).2 i t).1) hAt4 hPhysical4 hContinuous4 hFaces4
  have hSub2 :=
    common_subdivisions_of_actual_product_collars (μ := volume) physicalCore physicalCover ord₀ ord₁
      hCoverOpen hCover (fun p c i t => ((hLoc2 p c).2 i t).1) hAt2 hPhysical2 hContinuous2 hFaces2
  exact hStokesCommon ι nParts nFaces left right part T₃ T₁ k m kb kr mb mr
    cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ chart₄ chart₂ O₄ bulk₄ bulk₂ face₄ face₂
    marked₄ marked₂ domain₄ domain₂ trace₄ trace₂
    (fun p cell => ⟨(hRankTwo p cell).1, (hRankTwo p cell).2.1, (hLoc4 p cell).1⟩)
    (fun p cell => (hLoc2 p cell).1) hSub4 hSub2 hRankTwoBulk hAxisBulk

end KnotHolonomy.ProofExecution20261113.OriginalProductCollarBoxesSupplyTheirActualCommonFaceRefinement
