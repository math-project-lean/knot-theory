import SC30OriginalOverlapBandExhaustion
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT08PhysicalEulerPieceRanks
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open AlgebraicTopology TauCeti Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open scoped Matrix unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualSeifertCap
open Geometry.GP02 DG01 DG01.RationalCap PD06 DG08.CurrentMVShortExact
open KnotHolonomy.Topology.FiniteMultigraphTreeCover
open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
attribute [local instance] quotientTopology preservesBinaryBiproduct_of_preservesBiproduct

private def actualBandContractProduct (A C : Type) [TopologicalSpace A] [TopologicalSpace C]
    [ContractibleSpace C] : ContinuousMap.HomotopyEquiv (A × C) A :=
  ((ContinuousMap.HomotopyEquiv.refl A).prodCongr (ContractibleSpace.hequiv_unit C).some).trans
    (Homeomorph.prodPUnit A).toHomotopyEquiv

private def actualBandContractSum (U V : Type) [TopologicalSpace U] [TopologicalSpace V]
    [ContractibleSpace U] [ContractibleSpace V] :
    ContinuousMap.HomotopyEquiv (U ⊕ V) (Unit ⊕ Unit) := by
  let e := (ContractibleSpace.hequiv_unit U).some
  let f := (ContractibleSpace.hequiv_unit V).some
  let p : C(U ⊕ V,Unit ⊕ Unit) :=
    ⟨Sum.elim (fun _ => Sum.inl ()) (fun _ => Sum.inr ()),continuous_const.sumElim continuous_const⟩
  let q : C(Unit ⊕ Unit,U ⊕ V) :=
    ⟨Sum.elim (fun _ => Sum.inl (e.invFun ())) (fun _ => Sum.inr (f.invFun ())),
      continuous_const.sumElim continuous_const⟩
  have pq : p.comp q = ContinuousMap.id _ := by ext s; cases s <;> rfl
  let L := e.left_inv.some
  let R := f.left_inv.some
  let F (s : U ⊕ V) : C(unitInterval,U ⊕ V) :=
    Sum.elim (fun u : U => ⟨fun t => Sum.inl (L (t,u)),
      continuous_inl.comp (L.continuous.comp (continuous_id.prodMk continuous_const))⟩)
      (fun v : V => ⟨fun t => Sum.inr (R (t,v)),
      continuous_inr.comp (R.continuous.comp (continuous_id.prodMk continuous_const))⟩) s
  have cF : Continuous F := by
    apply Continuous.sumElim
    · apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_inl.comp (L.continuous.comp (continuous_snd.prodMk continuous_fst))
    · apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_inr.comp (R.continuous.comp (continuous_snd.prodMk continuous_fst))
  let H : C(unitInterval × (U ⊕ V),U ⊕ V) :=
    (⟨F,cF⟩ : C((U ⊕ V),C(unitInterval,U ⊕ V))).uncurry.comp
      ⟨fun z => (z.2,z.1),continuous_snd.prodMk continuous_fst⟩
  have eq : ContinuousMap.Homotopy (q.comp p) (ContinuousMap.id _) := by
    refine ⟨H,?_,?_⟩
    · rintro (u|v)
      · exact congrArg Sum.inl (L.map_zero_left u)
      · exact congrArg Sum.inr (R.map_zero_left v)
    · rintro (u|v)
      · exact congrArg Sum.inl (L.map_one_left u)
      · exact congrArg Sum.inr (R.map_one_left v)
  exact ⟨p,q,⟨eq⟩,by rw [pq]⟩

private theorem actualBandPosZeroOfDiscrete {A D : Type} [TopologicalSpace A] [TopologicalSpace D]
    [DiscreteTopology D] (e : ContinuousMap.HomotopyEquiv A D) (k : ℕ) (hk : k ≠ 0) :
    IsZero ((ct08QChain A).homology k) := by
  let f := SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom e.toFun)) coeff k
  letI : IsIso f := absoluteSupportEquiv e k
  exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat ℚ) k coeff (TopCat.of D) hk).of_iso (asIso f)

private theorem actualOriginalBandGraphAboveOne (n : ℕ) (hn : 0 < n) :
    IsZero ((ct08QChain Graph).homology (n+1)) := by
  let U := CutTreeSet source target bouquetTree
  let V := MiddleSet source target bouquetTree
  letI : ContractibleSpace U := cutTree_contractible source target bouquetTree (Classical.choice inferInstance)
  have hU : IsZero ((ct08QChain U).homology (n+1)) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace coeff (TopCat.of U) (by omega)
  letI : ContractibleSpace (Ioo (1/4 : ℝ) (3/4)) :=
    (convex_Ioo (𝕜 := ℝ) (1/4 : ℝ) (3/4)).contractibleSpace ⟨1/2, by norm_num⟩
  letI : ContractibleSpace LeftArmParameter :=
    (convex_Ioo (𝕜 := ℝ) (1/4 : ℝ) (2/5)).contractibleSpace ⟨13/40, by norm_num⟩
  letI : ContractibleSpace RightArmParameter :=
    (convex_Ioo (𝕜 := ℝ) (3/5 : ℝ) (3/4)).contractibleSpace ⟨27/40, by norm_num⟩
  have hV : IsZero ((ct08QChain V).homology (n+1)) :=
    actualBandPosZeroOfDiscrete ((middleHomeomorph source target bouquetTree).toHomotopyEquiv.trans
      (actualBandContractProduct _ _)) _ (by omega)
  have hI : IsZero ((ct08QChain (U ∩ V : Set Graph)).homology n) :=
    actualBandPosZeroOfDiscrete ((intersectionHomeomorph source target bouquetTree).toHomotopyEquiv.trans
      ((ContinuousMap.HomotopyEquiv.refl _).prodCongr (actualBandContractSum _ _))) _ (by omega)
  let X := TopCat.of Graph
  let M := signedPushoutComplex (currentSmallCoverChainPushout (X:=X) U V).toCommSq
  let E : M.ShortExact := currentSmallCoverChainShortExact (X:=X) U V
  let H := HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) (n+1)
  have two : IsZero (M.X₂.homology (n+1)) := by
    refine IsZero.of_iso ?_ (H.mapBiprod (ct08QChain U) (ct08QChain V))
    apply (IsZero.iff_id_eq_zero _).mpr
    apply biprod.hom_ext
    · exact hU.eq_of_tgt _ _
    · exact hV.eq_of_tgt _ _
  let F := HomologicalComplex.homologyMap M.g (n+1)
  letI : Epi F := (E.homology_exact₃ (n+1) n rfl).epi_f (hI.eq_of_tgt _ _)
  have small : IsZero (M.X₃.homology (n+1)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_epi F).mp
    rw [Category.comp_id,comp_zero]
    exact two.eq_of_src _ _
  have opens (i : Fin 2) : IsOpen (![U,V] i) := by
    fin_cases i
    · exact isOpen_cutTree source target bouquetTree
    · exact isOpen_middle source target bouquetTree
  have cover : (⋃ i : Fin 2, ![U,V] i) = univ := by
    rw [← cut_middle_cover source target bouquetTree]
    ext p
    simp only [mem_iUnion,Fin.exists_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,mem_union]
    rfl
  exact small.of_iso (smallSingularHomologyIso (X:=X) coeff _ opens cover (n+1)).symm

/-- Higher homology of the actual full outgoing band surface vanishes
by the genuine whole-rectangle spine and actual graph open cover. -/
theorem sc30_actual_original_surface_higher_zero (x : TargetSpectralPoint) (k : ℕ) (hk : 2 ≤ k) :
    IsZero ((ct08QChain (sourceCapSurface x).core.carrier).homology k) := by
  rw [show k = (k-1)+1 by omega]
  let e : ContinuousMap.HomotopyEquiv (sourceCapSurface x).core.carrier Graph := by
    unfold sourceCapSurface
    exact surfaceGraphEquiv _ _
  let f := SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom e.toFun)) coeff ((k-1)+1)
  letI : IsIso f := absoluteSupportEquiv e ((k-1)+1)
  exact (actualOriginalBandGraphAboveOne (k-1) (by omega)).of_iso (asIso f)

#print axioms sc30_actual_original_surface_higher_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
