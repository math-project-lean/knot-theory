import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import EvalT036
import TwoGauge036
import AbsRead036
import MiddleTrace036
import TopLine036
import SquareLaws036
import TraceInduction036
import PrismLifts036
import SplitTop036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff BigOperators
namespace Knot036.Chains
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative


variable {M : Type} [TopologicalSpace M] {T : TopCat.of M ⟶ TopCat.of M}

private abbrev move_homotopy (H : TopCat.Homotopy (𝟙 (TopCat.of M)) T) :=
  H.toSSet.toSimplicialObjectHomotopy.sSetChainComplexMap rationalCoeff

private def move_prism (H : TopCat.Homotopy (𝟙 (TopCat.of M)) T) (k : ℕ) :
    Ch M k →ₗ[ℚ] Ch M (k+1) :=
  ((move_homotopy H).hom k (k+1)).hom

private def move_endpoint (T : TopCat.of M ⟶ TopCat.of M) (k : ℕ) :
    Ch M k →ₗ[ℚ] Ch M k :=
  ((SSet.chainComplexMap (TopCat.toSSet.map T) rationalCoeff).f k).hom

private theorem move_prism_cell (H : TopCat.Homotopy (𝟙 (TopCat.of M)) T)
    (k : ℕ) (s : Simp M k) (q : ULift.{0} ℚ) :
    move_prism H k (cell s q) =
      -∑ i : Fin (k+1), (-1 : ℤ)^i.val • cell (prismSingular (P013Staircase.homotopyPrism H s) i) q := by
  let X := Singular (Y:=M)
  let L := H.toSSet.toSimplicialObjectHomotopy
  let P := P013Staircase.homotopyPrism H s
  have hι (i : Fin (k+1)) :
      X.ιChainComplex (R:=rationalCoeff) s ≫ (Limits.sigmaConst.obj rationalCoeff).map (L.h i) =
        X.ιChainComplex (R:=rationalCoeff) (prismSingular P i) := by
    rw [← P013Staircase.toSSet_staircase H s i]
    simp [L, Limits.sigmaConst, SSet.ιChainComplex, Limits.Sigma.map'] <;> rfl
  have he :
      X.ιChainComplex (R:=rationalCoeff) s ≫ (move_homotopy H).hom k (k+1) =
        -∑ i : Fin (k+1), (-1 : ℤ)^i.val • X.ιChainComplex
          (R:=rationalCoeff) (prismSingular P i) := by
    rw [P013Admissible.chainHomotopy_hom_succ]
    simp only [Preadditive.comp_neg, Preadditive.comp_sum, Preadditive.comp_zsmul, hι, L]
  let ev : (rationalCoeff ⟶ (X.chainComplex rationalCoeff).X (k+1)) →+ Ch M (k+1) := {
    toFun := fun m => ModuleCat.Hom.hom m q
    map_zero' := rfl
    map_add' _ _ := rfl }
  have hRead := congrArg ev he
  rw [map_neg, map_sum] at hRead
  simp_rw [map_zsmul] at hRead
  exact hRead

private theorem move_prism_fits (H : TopCat.Homotopy (𝟙 (TopCat.of M)) T)
    (k : ℕ) (K L : Species M)
    (h : ∀ s : Simp M k, s ∈ K.obj (Opposite.op ⦋k⦌) →
      ∀ i : Fin (k+1), prismSingular (P013Staircase.homotopyPrism H s) i ∈
        L.obj (Opposite.op ⦋k+1⦌))
    {c : Ch M k} (hc : c ∈ fits K k) : move_prism H k c ∈ fits L (k+1) := by
  refine fits_map K L (move_prism H k) (fun s hs q => ?_) hc
  rw [move_prism_cell]
  apply Submodule.neg_mem
  exact Submodule.sum_mem _ (fun i _ => (fits L (k+1)).toAddSubgroup.zsmul_mem (cell_fits L _ (h s hs i) q) _)

private theorem move_constant_native (N : NativeAtlasData M) {k : ℕ} (s : Simp M k)
    (p : M) (h : ∀ z, spl s z = p) : s ∈ (nativeSingular N).obj (Opposite.op ⦋k⦌) := by
  change nativeSmooth N (Opposite.op ⦋k⦌) s
  intro z
  obtain ⟨j, v, hv, hp⟩ := N.covers p
  refine ⟨j, Set.univ, isOpen_univ, mem_univ _, fun _ => v, contDiffOn_const,
    fun _ _ => hv, ?_⟩
  intro w _
  exact hp.trans (h w).symm

private theorem move_endpoint_lifted (N : NativeAtlasData M) (U : Set M) (k : ℕ)
    (p : M) (hT : ∀ x ∈ U, T x = p) {c : Ch M k} (hc : c ∈ onSet U k) :
    move_endpoint T k c ∈ lifted N k := by
  refine fits_map (insideSubcomplex U) (nativeSingular N) (move_endpoint T k)
    (fun s hs q => ?_) hc
  let X := Singular (Y:=M)
  let t : Simp M k := (TopCat.toSSet.map T).app (Opposite.op ⦋k⦌) s
  have ht : t ∈ (nativeSingular N).obj (Opposite.op ⦋k⦌) := by
    apply move_constant_native N t p
    intro z
    change T (spl s z) = p
    exact hT _ (hs z)
  have hRead : move_endpoint T k (cell s q) = cell t q :=
    ConcreteCategory.congr_hom
      (SSet.ι_chainComplexMap_f X X (TopCat.toSSet.map T) rationalCoeff s) q
  rw [hRead]
  exact cell_fits (nativeSingular N) t ht q

theorem move_cap {N : NativeAtlasData M} {U : Set M}
    (H : TopCat.Homotopy (𝟙 (TopCat.of M)) T) (h : nativeMove N U H) (n : ℕ) :
    capOk N U (n+1) := by
  obtain ⟨⟨p, hp⟩, hStay, hSmooth⟩ := h
  intro c hc hbd
  have hbN : face M n c ∈ lifted N n := by k036_done hbd
  let b := move_prism H (n+1) c
  have hb : b ∈ onSet U (n+2) := by
    refine move_prism_fits H (n+1) (insideSubcomplex U) (insideSubcomplex U) ?_ hc
    intro s hs i
    change ∀ z, spl (prismSingular (P013Staircase.homotopyPrism H s) i) z ∈ U
    intro z
    simp only [spl, prismSingular, Equiv.apply_symm_apply, ContinuousMap.comp_apply]
    change H ((stairPoint i z).2, spl s (stairPoint i z).1) ∈ U
    exact hStay _ _ (hs (stairPoint i z).1)
  have hdU : face M n c ∈ onSet U n := face_fits (insideSubcomplex U) hc
  have hd : face M n c ∈ fits (supported (nativeSingular N) U) n := by
    refine (fits_iff _ _).mpr (fun s hs => ?_)
    exact ⟨(fits_iff _ _).mp hbN s hs, (fits_iff _ _).mp hdU s hs⟩
  have hL : move_prism H n (face M n c) ∈ lifted N (n+1) := by
    refine move_prism_fits H n (supported (nativeSingular N) U) (nativeSingular N) ?_ hd
    intro s hs i
    change nativeSmooth N (Opposite.op ⦋n⦌) s ∧ (∀ z, spl s z ∈ U) at hs
    exact native_prism_membership N (P013Staircase.homotopyPrism H s) (hSmooth n s hs.2 hs.1) i
  have hE := move_endpoint_lifted N U (n+1) p hp hc
  let X := Singular (Y:=M)
  have hId : (SSet.chainComplexMap (TopCat.toSSet.map (𝟙 (TopCat.of M))) rationalCoeff).f (n+1) =
      𝟙 (((TopCat.toSSet.obj (TopCat.of M)).chainComplex rationalCoeff).X (n+1)) := by
    apply SSet.chainComplex_hom_ext
    intro s
    rw [SSet.ι_chainComplexMap_f, Category.comp_id, TopCat.toSSet.map_id] <;> rfl
  have hRel : (ComplexShape.down ℕ).Rel (n+1) n := by simp [ComplexShape.down_Rel]
  have hRel' : (ComplexShape.down ℕ).Rel (n+2) (n+1) := by simp [ComplexShape.down_Rel]
  have hComm := (move_homotopy H).comm (n+1)
  rw [dNext_eq _ hRel, prevD_eq _ hRel'] at hComm
  change (SSet.chainComplexMap (TopCat.toSSet.map (𝟙 (TopCat.of M))) rationalCoeff).f (n+1) =
    _ at hComm
  rw [hId] at hComm
  have he := ConcreteCategory.congr_hom hComm c
  change c = move_prism H n (face M n c) + face M (n+1) b +
    move_endpoint T (n+1) c at he
  have hread : c - face M (n+1) b =
      move_prism H n (face M n c) + move_endpoint T (n+1) c := by
    nth_rw 1 [he]
    abel
  refine ⟨b,hb,?_⟩
  rw [hread]
  exact (lifted N (n+1)).add_mem hL hE

#print axioms move_cap

end Knot036.Chains

end
