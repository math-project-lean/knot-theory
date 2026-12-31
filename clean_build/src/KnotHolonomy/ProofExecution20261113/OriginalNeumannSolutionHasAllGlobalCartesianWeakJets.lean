import KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasAFiniteInteriorAndNormalCollarCover
import KnotHolonomy.ProofExecution20261113.OriginalNeumannBoundaryJetsReturnToTheSamePhysicalCartesianChart
import KnotHolonomy.ProofExecution20261113.OriginalNeumannSolutionHasAllActualInteriorWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalFiniteCartesianWeakJetsGlueOnTheActualBall

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNeumannSolutionHasAllGlobalCartesianWeakJets

open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1012:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_FOUR_PUBLISHED_COVER_AND_JET_PARENTS"

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev B := Metric.ball (0 : X) 1
private abbrev S := Metric.sphere (0 : X) 1
private abbrev m : Measure X := volume
private abbrev res (O : Set X) := m.restrict O
private abbrev L (O : Set X) := Lp ℝ 2 (res O)
private abbrev T := PiLp 2 (fun _ : Fin 5 => L B)
private abbrev Word := List (Fin 4)
private abbrev d (f : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ f x (b i)

private abbrev value (u : T) : X → ℝ := ((u 0 : L B) : X → ℝ)
private abbrev first (u : T) (j : Fin 4) : X → ℝ := ((u j.succ : L B) : X → ℝ)

private def Weak (O : Set X) (f : X → ℝ) (g : Fin 4 → X → ℝ) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    ∀ i : Fin 4, (∫ x, g i x * φ x ∂(res O)) = -(∫ x, f x * d φ i x ∂(res O))

private theorem weak_readback {O : Set X} {f f' : X → ℝ} {g g' : Fin 4 → X → ℝ}
    (hw : Weak O f g) (hf : f =ᵐ[res O] f') (hg : ∀ j, g j =ᵐ[res O] g' j) :
    Weak O f' g' := by
  intro φ hφ hc hs j
  calc
    _ = ∫ x, g j x * φ x ∂(res O) := integral_congr_ae ((hg j).symm.mul EventuallyEq.rfl)
    _ = -(∫ x, f x * d φ j x ∂(res O)) := hw φ hφ hc hs j
    _ = _ := congrArg Neg.neg (integral_congr_ae (hf.mul EventuallyEq.rfl))

private structure LocalJets (O : Set X) (u : T) (N : ℕ) where
  field : Word → X → ℝ
  read : field [] =ᵐ[res O] value u
  readGrad : ∀ j : Fin 4, field [j] =ᵐ[res O] first u j
  mem : ∀ w, w.length ≤ N+1 → MemLp (field w) 2 (res O)
  weak : ∀ w, w.length ≤ N → Weak O (field w) (fun j => field (w ++ [j]))

private theorem ae_eq_on_cover {M : ℕ} {O : Fin M → Set X}
    (hO : ∀ i, IsOpen (O i)) (hCover : (⋃ i, O i) = B) {g g' : X → ℝ}
    (h : ∀ i, g =ᵐ[res (O i)] g') : g =ᵐ[res B] g' := by
  have hp (i : Fin M) : ∀ᵐ x ∂m, x ∈ O i → g x = g' x :=
    (ae_restrict_iff' (hO i).measurableSet).mp (h i)
  apply (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
  filter_upwards [eventually_all.mpr hp] with x hx hxB
  have hxUnion : x ∈ ⋃ i, O i := by
    rw [hCover]
    exact hxB
  obtain ⟨i,hi⟩ := mem_iUnion.mp hxUnion
  exact hx i hi

private theorem glue_local_arrays {ι : Type} [Fintype ι] (patch : ι → Set X)
    (hOpen : ∀ i, IsOpen (patch i)) (hCover : (⋃ i, patch i) = B)
    (u : T) (N : ℕ) (hLocal : ∀ i, Nonempty (LocalJets (patch i) u N)) :
    ∃ Z : Word → L B,
      Z [] = u 0 ∧ (∀ i : Fin 4, Z [i] = u i.succ) ∧
        ∀ w, w.length ≤ N → Weak B (Z w) (fun j x => Z (w ++ [j]) x) := by
  classical
  let e := Fintype.equivFin ι
  let O := patch ∘ e.symm
  have hO (i : Fin (Fintype.card ι)) : IsOpen (O i) := hOpen (e.symm i)
  have hCov : (⋃ i, O i) = B := by
    rw [← hCover]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨e.symm i,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨e i,by simpa [O] using hi⟩
  let localJets (i : Fin (Fintype.card ι)) : LocalJets (O i) u N :=
    Classical.choice (hLocal (e.symm i))
  let A (i : Fin (Fintype.card ι)) (w : Word) : L (O i) :=
    if hw : w.length ≤ N+1 then ((localJets i).mem w hw).toLp ((localJets i).field w)
    else 0
  have hRead (i : Fin (Fintype.card ι)) (w : Word) (hw : w.length ≤ N+1) :
      ((A i w : L (O i)) : X → ℝ) =ᵐ[res (O i)] (localJets i).field w := by
    rw [show A i w = ((localJets i).mem w hw).toLp ((localJets i).field w) from dite_eq_left hw]
    exact ((localJets i).mem w hw).coeFn_toLp
  have hBase (i : Fin (Fintype.card ι)) : ((A i [] : L (O i)) : X → ℝ) =ᵐ[res (O i)] value u :=
    (hRead i [] (by simp)).trans (localJets i).read
  have hW (i : Fin (Fintype.card ι)) (w : Word) (hw : w.length ≤ N) :
      Weak (O i) (A i w) (fun j x => A i (w ++ [j]) x) := by
    apply weak_readback ((localJets i).weak w hw) (hRead i w (by omega)).symm
    intro j
    exact (hRead i (w ++ [j]) (by simp only [List.length_append, List.length_singleton]; omega)).symm
  obtain ⟨Z,hZero,hLocalZ,hWeak,_⟩ :=
    OriginalFiniteCartesianWeakJetsGlueOnTheActualBall.same_finite_local_cartesian_derivative_words_glue_with_actual_values
      N (Fintype.card ι) O hO hCov (u 0) A hBase hW
  refine ⟨Z,hZero,?_,hWeak⟩
  intro j
  apply Lp.ext
  apply ae_eq_on_cover hO hCov
  intro i
  have hw : ([j] : Word).length ≤ N+1 := by simp
  exact ((hLocalZ i [j] hw).trans (hRead i [j] hw)).trans ((localJets i).readGrad j)

run_cmd recordBoundary "SAME_FINITE_LOCAL_WORD_VALUES"

private theorem finite_interior_balls {C : Set X} (hC : IsCompact C) (hCB : C ⊆ B) (q : ℝ) (hq : 0 < q) :
    ∃ δ : ℝ, ∃ centers : Finset X, 0 < δ ∧
      (∀ y ∈ centers, Metric.ball y δ ⊆ B) ∧
      C ⊆ ⋃ y ∈ centers, Metric.ball y (δ / q) := by
  classical
  by_cases hNonempty : C.Nonempty
  · obtain ⟨x, hx, hMax⟩ := hC.exists_isMaxOn hNonempty (continuous_norm.continuousOn :
      ContinuousOn (fun z : X => ‖z‖) C)
    let δ : ℝ := 1 - ‖x‖
    have hxNorm : ‖x‖ < 1 := by
      simpa only [B, Metric.mem_ball, dist_zero_right] using hCB hx
    have hδ : 0 < δ := sub_pos.mpr hxNorm
    have hCover : C ⊆ ⋃ y ∈ C, Metric.ball y (δ / q) := by
      intro y hy
      exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, Metric.mem_ball_self (div_pos hδ hq)⟩⟩
    obtain ⟨centers, hCent, hFin, hSmall⟩ :=
      hC.elim_finite_subcover_image (fun _ _ => Metric.isOpen_ball) hCover
    refine ⟨δ, hFin.toFinset, hδ, ?_, ?_⟩
    · intro y hy z hz
      have hyC : y ∈ C := hCent (hFin.mem_toFinset.mp hy)
      have hyNorm : ‖y‖ ≤ ‖x‖ := hMax hyC
      have hzDist := Metric.mem_ball.mp hz
      apply Metric.mem_ball.mpr
      calc
        dist z 0 ≤ dist z y + dist y 0 := dist_triangle z y 0
        _ < δ + ‖x‖ := by
          rw [dist_zero_right]
          exact add_lt_add_of_lt_of_le hzDist hyNorm
        _ = 1 := sub_add_cancel 1 ‖x‖
    · simpa only [hFin.mem_toFinset] using hSmall
  · refine ⟨1, ∅, zero_lt_one, by simp, ?_⟩
    intro x hx
    exact (hNonempty ⟨x, hx⟩).elim
private abbrev Rot := X ≃ₗᵢ[ℝ] X
private abbrev n : Fin 4 := 3
private abbrev height (z : X) := inner ℝ z (b n)
private abbrev tang (z : X) := z - height z • b n
private abbrev collarDomain : Set X := {z | ‖tang z‖ < 1 ∧ height z < 1}
private abbrev collar (O : Rot) (z : X) :=
  (1 - height z) • O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n)

private abbrev full (ρ : ℝ) (O : Rot) : Set X := collar O '' Metric.ball (0 : X) ρ
private abbrev positive (ρ : ℝ) (O : Rot) : Set X :=
  collar O '' (Metric.ball (0 : X) ρ ∩ {z : X | 0 < height z})

private theorem finite_matched_cover {ρ q : ℝ} (hq : 1 ≤ q) (rotations : Finset Rot)
    (hPatch : ∀ O ∈ rotations, IsOpen (full ρ O) ∧ positive ρ O = B ∩ full ρ O)
    (hSphere : S ⊆ ⋃ O ∈ rotations, full ρ O) :
    ∃ δ : ℝ, ∃ centers : Finset X, 0 < δ ∧ (∀ y ∈ centers, Metric.ball y δ ⊆ B) ∧
      let O : ((↥rotations) ⊕ (↥centers)) → Set X :=
        Sum.elim (fun o => positive ρ o.val) (fun y => Metric.ball y.val (δ/q))
      (∀ i, IsOpen (O i)) ∧ (⋃ i, O i) = B := by
  let C := Metric.closedBall (0 : X) 1 \ (⋃ O ∈ rotations, full ρ O)
  have hOpen : IsOpen (⋃ O ∈ rotations, full ρ O) :=
    isOpen_iUnion (fun O => isOpen_iUnion (fun hO => (hPatch O hO).1))
  have hC : IsCompact C := (isCompact_closedBall (0 : X) 1).diff hOpen
  have hCB : C ⊆ B := by
    intro x hx
    have hxle : dist x 0 ≤ (1 : ℝ) := Metric.mem_closedBall.mp hx.1
    refine Metric.mem_ball.mpr (lt_of_le_of_ne hxle ?_)
    intro hDist
    exact hx.2 (hSphere (Metric.mem_sphere.mpr hDist))
  obtain ⟨δ,centers,hδ,hBig,hSmall⟩ := finite_interior_balls hC hCB q (lt_of_lt_of_le zero_lt_one hq)
  let O : ((↥rotations) ⊕ (↥centers)) → Set X :=
    Sum.elim (fun o => positive ρ o.val) (fun y => Metric.ball y.val (δ/q))
  have hOpenO (i : ((↥rotations) ⊕ (↥centers))) : IsOpen (O i) := by
    rcases i with o | y
    · change IsOpen (positive ρ o.val)
      rw [(hPatch o.val o.property).2]
      exact Metric.isOpen_ball.inter (hPatch o.val o.property).1
    · exact Metric.isOpen_ball
  refine ⟨δ,centers,hδ,hBig,hOpenO,?_⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨idx,hIdx⟩ := mem_iUnion.mp hx
    rcases idx with o | y
    · have h : x ∈ positive ρ o.val := hIdx
      rw [(hPatch o.val o.property).2] at h
      exact h.1
    · exact hBig y.val y.property (Metric.ball_subset_ball (div_le_self hδ.le hq) hIdx)
  · intro x hx
    by_cases h : x ∈ ⋃ O ∈ rotations, full ρ O
    · obtain ⟨o,ho,hxO⟩ := mem_iUnion₂.mp h
      refine mem_iUnion.mpr ⟨Sum.inl ⟨o,ho⟩,?_⟩
      change x ∈ positive ρ o
      rw [(hPatch o ho).2]
      exact ⟨hx,hxO⟩
    · obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hSmall ⟨Metric.ball_subset_closedBall hx,h⟩)
      exact mem_iUnion.mpr ⟨Sum.inr ⟨y,hy⟩,hxy⟩

theorem same_original_neumann_solution_has_every_finite_global_cartesian_weak_order :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  let m : Measure E4 := volume;
  let B := Metric.ball (0 : E4) 1;
  let μ := m.restrict B;
  let LpB := Lp ℝ 2 μ;
  let T := PiLp 2 (fun _ : Fin 5 => LpB);
  let V := fun (a : T) => ((a 0 : LpB) : E4 → ℝ);
  let H := fun (a : T) (j : Fin 4) => ((a j.succ : LpB) : E4 → ℝ);
  let W := fun (Ω : Set E4) (v : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂(m.restrict Ω)) =
        -(∫ x : E4, v x * d φ j x ∂(m.restrict Ω));
  ∀ (u : T) (f : LpB) (fSmooth : E4 → ℝ),
      ContDiff ℝ ∞ fSmooth → (fun x => f x) =ᵐ[μ] fSmooth →
      W B (V u) (H u) →
      (∀ v : T, W B (V v) (H v) →
        (∑ i : Fin 4, ∫ x : E4, H u i x * H v i x ∂μ) =
          -(∫ x : E4, f x * V v x ∂μ)) →
      ∀ N : ℕ,
        ∃ Z : List (Fin 4) → LpB,
          Z [] = u 0 ∧ (∀ i : Fin 4, Z [i] = u i.succ) ∧
          ∀ (w : List (Fin 4)), w.length ≤ N →
            W B (Z w) (fun j x => Z (w ++ [j]) x) := by
  intro E4 b₀ d₀ m₀ B₀ μ₀ LpB T₀ V₀ H₀ W₀ u f fSmooth hSmooth hf hWeak hNeumann N
  classical
  obtain ⟨r,hr,_,hR,hBoundary⟩ :=
    OriginalNeumannBoundaryJetsReturnToTheSamePhysicalCartesianChart.same_physical_neumann_cartesian_jets_are_the_exact_collar_pushforwards
  let r₀ := r / (4 : ℝ)^(N+3)
  let ρ : ℝ := r₀/4
  have hr₀ : 0 < r₀ := div_pos hr (by positivity)
  have hrle : r₀ ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
  have hK : Metric.closedBall (0 : X) r₀ ⊆ collarDomain :=
    (Metric.closedBall_subset_closedBall hrle).trans hR
  have hMatch : ρ = r / (4 : ℝ)^((N+1)+3) := by
    change r / (4 : ℝ)^(N+3) / 4 = r / (4 : ℝ)^(N+3+1)
    rw [pow_succ (4 : ℝ) (N+3), div_div]
  obtain ⟨_,rotations,_,_,hPatch,_,hSphere,_⟩ :=
    OriginalUnitBallHasAFiniteInteriorAndNormalCollarCover.the_original_ball_is_covered_by_the_actual_quarter_radius_collars_and_interior_balls
      r₀ hr₀ hK
  have hq : 1 ≤ (4 : ℝ)^(N+2) := one_le_pow₀ (by norm_num)
  obtain ⟨δ,centers,hδ,hBig,hOpen,hCover⟩ := finite_matched_cover hq rotations hPatch hSphere
  let O : ((↥rotations) ⊕ (↥centers)) → Set X :=
    Sum.elim (fun o => positive ρ o.val) (fun y => Metric.ball y.val (δ/(4 : ℝ)^(N+2)))
  apply glue_local_arrays O hOpen hCover u N
  intro i
  rcases i with o | y
  · change Nonempty (LocalJets (positive ρ o.val) u N)
    rw [hMatch]
    obtain ⟨_,_,_,_,_,jet,_,_,_,hVal,hGrad,_,hMem,hW⟩ :=
      hBoundary o.val u f fSmooth hSmooth hf hWeak hNeumann (N+1)
    exact ⟨⟨jet,hVal,fun j => hGrad j (by omega),hMem,fun w hw => hW w (by omega)⟩⟩
  · change Nonempty (LocalJets (Metric.ball y.val (δ/(4 : ℝ)^(N+2))) u N)
    obtain ⟨Z,G,hVal,hGrad,hRows,hStep⟩ :=
      OriginalNeumannSolutionHasAllActualInteriorWeakJets.same_original_neumann_solution_has_all_finite_interior_weak_jets
        δ y.val hδ (hBig y.val y.property) u f fSmooth hSmooth hf hWeak hNeumann (N+1)
    refine ⟨⟨Z,hVal,fun j => (hStep [] (by simp) j).trans (hGrad j),
      fun w hw => (hRows w hw).1,?_⟩⟩
    intro w hw
    exact weak_readback (hRows w (by omega)).2.2.1 EventuallyEq.rfl (fun j => (hStep w (by omega) j).symm)

run_cmd recordBoundary "SAME_GLOBAL_VALUE_AND_FIRST_CARTESIAN_JETS"

end KnotHolonomy.ProofExecution20261113.OriginalNeumannSolutionHasAllGlobalCartesianWeakJets
