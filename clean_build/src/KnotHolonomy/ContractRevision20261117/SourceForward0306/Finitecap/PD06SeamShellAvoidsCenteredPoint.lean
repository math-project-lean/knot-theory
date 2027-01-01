import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualSignedSeamShell
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Convexity DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01
theorem outerFaces_miss_clamped_seam_center (ε : ℝ) (he : 0<ε) (π : permN 4) (b : Bool)
    (other : b = false ∨ π 3 ≠ 3) (t : StdSimplex ℝ (Fin 4)) :
    let y := (integralSingularSimplexEquiv 3 _ (fourFace π (if b then 4 else 0))) t
    ¬ (tanCube (tangentialProjection y) = 0 ∧ inwardTime ε y = 0) := by
  dsimp only
  intro ⟨tan,norm⟩
  let y := (integralSingularSimplexEquiv 3 _ (fourFace π (if b then 4 else 0))) t
  have ten (i : Fin 3) : unitClamp (y i.castSucc) = 0 := congrFun tan i
  have normal : unitClamp (y 3) = -1 := by
    change ε / 4 * (unitClamp (y 3)+1) = 0 at norm
    rcases mul_eq_zero.mp norm with h|h <;> linarith
  have epi := four_endpoint_coordinate π b t
  change y (π (if b then 3 else 0)) = (if b then (-1:ℝ) else 1) at epi
  cases b with
  | false =>
    change y (π 0) = 1 at epi
    generalize π 0 = i at epi
    fin_cases i
    · change y 0 = 1 at epi;have := ten 0;change unitClamp (y 0) = 0 at this;norm_num [epi,unitClamp] at this
    · change y 1 = 1 at epi;have := ten 1;change unitClamp (y 1) = 0 at this;norm_num [epi,unitClamp] at this
    · change y 2 = 1 at epi;have := ten 2;change unitClamp (y 2) = 0 at this;norm_num [epi,unitClamp] at this
    · change y 3 = 1 at epi;norm_num [epi,unitClamp] at normal
  | true =>
    change y (π 3) = -1 at epi
    have neq : π 3 ≠ 3 := other.resolve_left (by decide)
    generalize π 3 = i at epi neq
    fin_cases i
    · change y 0 = -1 at epi;have := ten 0;change unitClamp (y 0) = 0 at this;norm_num [epi,unitClamp] at this
    · change y 1 = -1 at epi;have := ten 1;change unitClamp (y 1) = 0 at this;norm_num [epi,unitClamp] at this
    · change y 2 = -1 at epi;have := ten 2;change unitClamp (y 2) = 0 at this;norm_num [epi,unitClamp] at this
    · exact neq rfl
theorem shellSet_compact {Y : Type} [TopologicalSpace Y] (g : Bool → C(V 4,Y)) : IsCompact (shellSet g) := by
  let U (i : Bool × Bool × permN 4) := range (fun t => g i.1 ((integralSingularSimplexEquiv 3 _ (fourFace i.2.2 (if i.2.1 then 4 else 0))) t))
  let S := {i : Bool × Bool × permN 4 | i.2.1 = false ∨ i.2.2 3 ≠ 3}
  have eq : shellSet g = ⋃ i : S,U i.val := by
    ext y;constructor
    · rintro ⟨side,b,π,h,h'⟩;exact mem_iUnion.mpr ⟨⟨(side,b,π),h⟩,h'⟩
    · rintro h;obtain ⟨i,hi⟩ := mem_iUnion.mp h;exact ⟨i.val.1,i.val.2.1,i.val.2.2,i.property,hi⟩
  rw [eq];apply isCompact_iUnion;intro i; dsimp only [U]; apply isCompact_range; fun_prop
#print axioms outerFaces_miss_clamped_seam_center
#print axioms shellSet_compact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
