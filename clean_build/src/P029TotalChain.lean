import P029TotalIntegration
import P029CochainRowDifferential
import P029AbsoluteFiltration
import P029RelativeFiltration
import P029LocalNaturality

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16384
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029TotalIntegration
open SC01 DR01 SC20Actual SC22 AD05H1051 AD05T1059
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02ActualRelativeSignedSquares P022SelectedOrdered
open DR02ActualRelativeHorizontal DR02ActualProductNilpotence DR02ActualFiniteContraction
open DR02ActualOrdinaryHorizontal DR02ActualOrdinaryWeighted P029Ordered
attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "L" => P023DR04Labels.Label x d n hn raw
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, AddCommGroup (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, Module ℂ (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, AddCommGroup (localRelative x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, Module ℂ (localRelative x d n hn V q) := fun _ => inferInstance

@[simp] theorem absolute_apply (N : ℕ) (a : P029Absolute.Total x d n hn raw N)
    (q : ℕ) (s : Finset L) :
    (absolute x d n hn raw N a).val.val q s =
      P029LocalComplex.absolute x d n hn (W x d n hn raw s) q (a.val.val q s) := rfl
@[simp] theorem relative_apply (N : ℕ) (a : P029RelativeCoordinates.Total x d n hn raw N)
    (q : ℕ) (s : Finset L) :
    (relative x d n hn raw N a).val.val q s =
      P029LocalComplex.relative x d n hn (W x d n hn raw s) q (a.val.val q s) := rfl

/-- The local integral commutes with the literal signed total differential,
including the horizontal-degree-zero and vertical-degree-zero edge cases. -/
theorem absolute_chain (N : ℕ) (a : P029Absolute.Total x d n hn raw N) :
    P029CochainTotal.absoluteD x d n hn raw N (absolute x d n hn raw N a) =
      absolute x d n hn raw (N+1) (P029Absolute.differential x d n hn raw N a) := by
  apply P029Ordered.coordinate_ext x d n hn raw
    (P029CochainTotal.AbsCells x d n hn raw) (N+1)
  rintro ⟨⟨p,q⟩,hpq⟩ l
  change actualOrderedLabels (ι:=Fin (count x d n hn raw)) (p+1) at l
  change p+q=N+1 at hpq
  rw [absolute_apply]
  have hsourced : (P029Absolute.differential x d n hn raw N a).val.val =
      P029Absolute.D x d n hn raw a.val.val := rfl
  rw [hsourced]
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      let b : actualDiagonal N := ⟨(0,q),by omega⟩
      have hlo : ∀ r (s : Finset L), s.card < b.val.1+1 →
          (absolute x d n hn raw N a).val.val r s = 0 := by
        intro r s hs
        have he : s=∅ := Finset.card_eq_zero.mp (by dsimp [b] at hs; omega)
        subst s
        exact (absolute x d n hn raw N a).val.property r
      have hla : ∀ r (s : Finset L), s.card < (indexSet x d n hn raw l).card →
          a.val.val r s = 0 := by
        intro r s hs
        rw [indexSet_card] at hs
        have he : s=∅ := Finset.card_eq_zero.mp (by omega)
        subst s
        exact a.val.property r
      rw [P029CochainTotal.absoluteD_leading_vertical x d n hn raw N
        (absolute x d n hn raw N a) b hlo l]
      dsimp only [b]
      change _ = P029LocalComplex.absolute x d n hn
        (W x d n hn raw (indexSet x d n hn raw l)) (q+1)
        (P029Absolute.D x d n hn raw a.val.val (q+1) (indexSet x d n hn raw l))
      rw [P029Absolute.D_succ]
      change _ = P029LocalComplex.absolute x d n hn
        (W x d n hn raw (indexSet x d n hn raw l)) (q+1)
        (P029Absolute.Delta x d n hn raw a.val.val (q+1) (indexSet x d n hn raw l) +
          P029Absolute.absV x d n hn raw q (a.val.val q) (indexSet x d n hn raw l))
      simp only [P029Absolute.Delta_leading x d n hn raw a.val.val _ hla (q+1),zero_add,P029Absolute.absV_apply]
      simp only [b, pow_zero, one_zsmul, absolute_apply,
        indexSet_card, verticalSign, Nat.zero_add, pow_one, neg_neg, one_smul]
      exact P029LocalComplex.absolute_chain x d n hn
        (W x d n hn raw (indexSet x d n hn raw l)) q _
  | succ p =>
    cases q with
    | zero =>
      let b : actualDiagonal N := ⟨(p,0),by omega⟩
      rw [P029CochainTotal.absoluteD_row_horizontal_zero x d n hn raw N
        (absolute x d n hn raw N a) b rfl l]
      dsimp only [b]
      rw [P029Absolute.D_zero]
      exact (P029LocalComplex.absolute_horizontal x d n hn raw p 0 (a.val.val 0) l).symm
    | succ q =>
      cases N with
      | zero => omega
      | succ N =>
        let b : actualDiagonal N := ⟨(p,q),by omega⟩
        rw [P029CochainTotal.absoluteD_row_mixed x d n hn raw N
          (absolute x d n hn raw (N+1) a) b l]
        dsimp only [b]
        rw [P029Absolute.D_succ]
        change _ = P029LocalComplex.absolute x d n hn
          (W x d n hn raw (indexSet x d n hn raw l)) (q+1)
          (P029Absolute.Delta x d n hn raw a.val.val (q+1) (indexSet x d n hn raw l) +
            P029Absolute.absV x d n hn raw q (a.val.val q) (indexSet x d n hn raw l))
        rw [map_add,P029Absolute.Delta_apply,P029LocalComplex.absolute_horizontal,
          P029Absolute.absV_apply,map_smul,← P029LocalComplex.absolute_chain]
        have hs : verticalSign (indexSet x d n hn raw l).card =
            (((-1 : ℤ)^(p+1) : ℂ)) :=
          P029CochainTotal.verticalSign_indexSet x d n hn raw l
        rw [hs,← Int.cast_pow,Int.cast_smul_eq_zsmul ℂ]
        rfl

/-- The local integral commutes with the literal signed total differential,
including the horizontal-degree-zero and vertical-degree-zero edge cases. -/
theorem relative_chain (N : ℕ) (a : P029RelativeCoordinates.Total x d n hn raw N) :
    P029CochainTotal.relativeD x d n hn raw N (relative x d n hn raw N a) =
      relative x d n hn raw (N+1) (P029RelativeCoordinates.differential x d n hn raw N a) := by
  apply P029Ordered.coordinate_ext x d n hn raw
    (P029CochainTotal.RelCells x d n hn raw) (N+1)
  rintro ⟨⟨p,q⟩,hpq⟩ l
  change actualOrderedLabels (ι:=Fin (count x d n hn raw)) (p+1) at l
  change p+q=N+1 at hpq
  rw [relative_apply]
  have hsourced : (P029RelativeCoordinates.differential x d n hn raw N a).val.val =
      D x d n hn raw a.val.val := P029RelativeCoordinates.differential_readback x d n hn raw N a
  rw [hsourced]
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      let b : actualDiagonal N := ⟨(0,q),by omega⟩
      have hlo : ∀ r (s : Finset L), s.card < b.val.1+1 →
          (relative x d n hn raw N a).val.val r s = 0 := by
        intro r s hs
        have he : s=∅ := Finset.card_eq_zero.mp (by dsimp [b] at hs; omega)
        subst s
        exact (relative x d n hn raw N a).val.property r
      have hla : ∀ r (s : Finset L), s.card < (indexSet x d n hn raw l).card →
          a.val.val r s = 0 := by
        intro r s hs
        rw [indexSet_card] at hs
        have he : s=∅ := Finset.card_eq_zero.mp (by omega)
        subst s
        exact a.val.property r
      rw [P029CochainTotal.relativeD_leading_vertical x d n hn raw N
        (relative x d n hn raw N a) b hlo l]
      dsimp only [b]
      change _ = P029LocalComplex.relative x d n hn
        (W x d n hn raw (indexSet x d n hn raw l)) (q+1)
        (D x d n hn raw a.val.val (q+1) (indexSet x d n hn raw l))
      rw [P029RelativeFiltration.native_D_succ]
      change _ = P029LocalComplex.relative x d n hn
        (W x d n hn raw (indexSet x d n hn raw l)) (q+1)
        (DR02ActualRelativeHorizontal.delta x d n hn raw (q+1) (a.val.val (q+1)) (indexSet x d n hn raw l) +
          V x d n hn raw q (a.val.val q) (indexSet x d n hn raw l))
      simp only [P029RelativeFiltration.native_delta_leading x d n hn raw a.val.val _ hla (q+1),zero_add,DR02ActualRelativeSignedSquares.vertical_apply]
      simp only [b, pow_zero, one_zsmul, relative_apply,
        indexSet_card, verticalSign, Nat.zero_add, pow_one, neg_neg, one_smul]
      exact P029LocalComplex.relative_chain x d n hn
        (W x d n hn raw (indexSet x d n hn raw l)) q _
  | succ p =>
    cases q with
    | zero =>
      let b : actualDiagonal N := ⟨(p,0),by omega⟩
      rw [P029CochainTotal.relativeD_row_horizontal_zero x d n hn raw N
        (relative x d n hn raw N a) b rfl l]
      dsimp only [b]
      rw [P029RelativeFiltration.native_D_zero]
      exact (P029LocalComplex.relative_horizontal x d n hn raw p 0 (a.val.val 0) l).symm
    | succ q =>
      cases N with
      | zero => omega
      | succ N =>
        let b : actualDiagonal N := ⟨(p,q),by omega⟩
        rw [P029CochainTotal.relativeD_row_mixed x d n hn raw N
          (relative x d n hn raw (N+1) a) b l]
        dsimp only [b]
        rw [P029RelativeFiltration.native_D_succ]
        change _ = P029LocalComplex.relative x d n hn
          (W x d n hn raw (indexSet x d n hn raw l)) (q+1)
          (DR02ActualRelativeHorizontal.delta x d n hn raw (q+1) (a.val.val (q+1)) (indexSet x d n hn raw l) +
            V x d n hn raw q (a.val.val q) (indexSet x d n hn raw l))
        rw [map_add,P029LocalComplex.relative_horizontal,
          DR02ActualRelativeSignedSquares.vertical_apply,map_smul,← P029LocalComplex.relative_chain]
        have hs : verticalSign (indexSet x d n hn raw l).card =
            (((-1 : ℤ)^(p+1) : ℂ)) :=
          P029CochainTotal.verticalSign_indexSet x d n hn raw l
        rw [hs,← Int.cast_pow,Int.cast_smul_eq_zsmul ℂ]
        rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029TotalIntegration
