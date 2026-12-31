import KnotHolonomy.ProofExecution20261021.Task0304ActualDegreeOneChainSplit
import KnotHolonomy.ProofExecution20261021.Task0304ActualC0InclusionIntersection
import KnotHolonomy.ProofExecution20261021.Task0304ActualH0BoundaryLift
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Tactic.Abel

/-!
The three actual-chain supplier imports remain planned until their canonical
adoption. This consumer uses actual rational singular homology throughout.
It supplies no physical cover or surface-to-cover transport.
-/
noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.ProofExecution20261021.Task0304SingularMidpointSubdivisionOne
open KnotHolonomy.ProofExecution20261021.Task0304ActualDegreeOneChainSplit
open KnotHolonomy.ProofExecution20261021.Task0304ActualC0InclusionIntersection
open KnotHolonomy.ProofExecution20261021.Task0304ActualH0BoundaryLift

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualH1CoverSurjection

set_option autoImplicit false

/-- In the actual degree-one homology, zero means an actual C2 boundary. -/
private theorem actual_cycle_class_zero_iff_boundary
    (X : TopCat.{u}) (z : (rationalSingularChains X).cycles 1) :
    (((rationalSingularChains X).homologyπ 1).hom z = 0) ↔
      ∃ b : (rationalSingularChains X).X 2,
        ((rationalSingularChains X).d 2 1).hom b =
          ((rationalSingularChains X).iCycles 1).hom z := by
  let K := rationalSingularChains X
  let S : ShortComplex (ModuleCat.{u} ℚ) :=
    ShortComplex.mk (K.toCycles 2 1) (K.homologyπ 1)
      (K.toCycles_comp_homologyπ 2 1)
  have hS : S.Exact :=
    S.exact_of_g_is_cokernel
      (K.homologyIsCokernel (i := 2) (j := 1) (ChainComplex.prev ℕ 1))
  have hex :
      ∀ q : K.cycles 1, (K.homologyπ 1).hom q = 0 →
        ∃ b : K.X 2, (K.toCycles 2 1).hom b = q :=
    S.moduleCat_exact_iff.mp hS
  have hto (b : K.X 2) :
      (K.iCycles 1).hom ((K.toCycles 2 1).hom b) = (K.d 2 1).hom b := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
      congrArg (fun f : K.X 2 ⟶ K.X 1 => f.hom b) (K.toCycles_i 2 1)
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := hex z hz
    exact ⟨b, (hto b).symm.trans (congrArg (K.iCycles 1).hom hb)⟩
  · rintro ⟨b, hb⟩
    have hinj : Function.Injective (K.iCycles 1).hom :=
      (ModuleCat.mono_iff_injective (K.iCycles 1)).mp inferInstance
    have hbc : (K.toCycles 2 1).hom b = z := hinj ((hto b).trans hb)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply, hbc] using
      congrArg (fun f : K.X 2 ⟶ K.homology 1 => f.hom b)
        (K.toCycles_comp_homologyπ 2 1)

/-- A connected nonempty overlap and H1(V)=0 make the actual H1(U) map surjective. -/
theorem actual_h1_open_cover_inclusion_surjective
    (X : TopCat.{u}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ)
    (x0 : (U ∩ V : Set X))
    (hpath : ∀ x : (U ∩ V : Set X), Nonempty (Path x0 x))
    (hVzero : Subsingleton (H1Functor.obj (TopCat.of (V : Set X)))) :
    Function.Surjective (H1Functor.map (subtypeInclusion X U)).hom := by
  classical
  let K := rationalSingularChains X
  let KU := rationalSingularChains (TopCat.of (U : Set X))
  let KV := rationalSingularChains (TopCat.of (V : Set X))
  let I : TopCat.{u} := TopCat.of (U ∩ V : Set X)
  let KI := rationalSingularChains I
  let fU := subtypeInclusion X U
  let fV := subtypeInclusion X V
  let fL := intersectionToLeft X U V
  let fR := intersectionToRight X U V
  let φU := rationalSingularChainMap fU
  let φV := rationalSingularChainMap fV
  let φL := rationalSingularChainMap fL
  let φR := rationalSingularChainMap fR
  have hnat (A B : TopCat.{u}) (f : A ⟶ B)
      (a : (rationalSingularChains A).X 1) :
      ((rationalSingularChains B).d 1 0).hom
          (((rationalSingularChainMap f).f 1).hom a) =
        ((rationalSingularChainMap f).f 0).hom
          (((rationalSingularChains A).d 1 0).hom a) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
      congrArg
        (fun g : (rationalSingularChains A).X 1 ⟶
          (rationalSingularChains B).X 0 => g.hom a)
        ((rationalSingularChainMap f).comm 1 0)
  intro h
  have hsurj : Function.Surjective (K.homologyπ 1).hom :=
    (ModuleCat.epi_iff_surjective (K.homologyπ 1)).mp inferInstance
  obtain ⟨q, hq⟩ := hsurj h
  let c : K.X 1 := (K.iCycles 1).hom q
  have hc : (K.d 1 0).hom c = 0 := by
    simpa only [c, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] using
      congrArg (fun f : K.cycles 1 ⟶ K.X 0 => f.hom q) (K.iCycles_d 1 0)
  obtain ⟨_, cU, cV, T, _, hT⟩ :=
    actual_sd1_power_split_global_boundary X U V hU hV hcover c
  have hddT : (K.d 1 0).hom ((K.d 2 1).hom T) = 0 := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] using
      congrArg (fun f : K.X 2 ⟶ K.X 0 => f.hom T) (K.d_comp_d 2 1 0)
  have hbalance :
      (φU.f 0).hom ((KU.d 1 0).hom cU) =
        (φV.f 0).hom (-((KV.d 1 0).hom cV)) := by
    have hsum :
        (φU.f 0).hom ((KU.d 1 0).hom cU) +
          (φV.f 0).hom ((KV.d 1 0).hom cV) = 0 := by
      with_unfolding_all
        let D : K.X 1 →ₗ[ℚ] K.X 0 := (K.d 1 0).hom
        let xU : K.X 1 := (φU.f 1).hom cU
        let xV : K.X 1 := (φV.f 1).hom cV
        have hT' : (K.d 2 1).hom T = xU + xV - c := hT
        have hc' : D c = 0 := hc
        have hddT' : D ((K.d 2 1).hom T) = 0 := hddT
        have heval : D (xU + xV - c) = D xU + D xV :=
          (map_sub D (xU + xV) c).trans
            ((congrArg₂ (fun p q : K.X 0 => p - q)
              (map_add D xU xV) hc').trans (sub_zero _))
        have hzero : D (xU + xV - c) = 0 :=
          (congrArg D hT').symm.trans hddT'
        have hUeval :
            D xU = (φU.f 0).hom ((KU.d 1 0).hom cU) :=
          hnat (TopCat.of (U : Set X)) X fU cU
        have hVeval :
            D xV = (φV.f 0).hom ((KV.d 1 0).hom cV) :=
          hnat (TopCat.of (V : Set X)) X fV cV
        have hadd :
            D xU + D xV =
              (φU.f 0).hom ((KU.d 1 0).hom cU) +
                (φV.f 0).hom ((KV.d 1 0).hom cV) :=
          congrArg₂ (fun p q : K.X 0 => p + q) hUeval hVeval
        exact hadd.symm.trans (heval.symm.trans hzero)
    rw [map_neg]
    exact eq_neg_iff_add_eq_zero.mpr hsum
  obtain ⟨z, hzL, hzR⟩ :=
    actualC0_intersection_lift X U V
      ((KU.d 1 0).hom cU) (-((KV.d 1 0).hom cV)) hbalance
  obtain ⟨b, hb⟩ := actual_c0_boundary_lift fL x0 hpath z cU hzL
  let u : KU.X 1 := cU - (φL.f 1).hom b
  let v : KV.X 1 := cV + (φR.f 1).hom b
  have hu : (KU.d 1 0).hom u = 0 := by
    rw [show u = cU - (φL.f 1).hom b from rfl, map_sub,
      hnat I (TopCat.of (U : Set X)) fL b, hb, hzL, sub_self]
  have hv : (KV.d 1 0).hom v = 0 := by
    rw [show v = cV + (φR.f 1).hom b from rfl, map_add,
      hnat I (TopCat.of (V : Set X)) fR b, hb, hzR, add_neg_cancel]
  have hnext : (ComplexShape.down ℕ).next 1 = 0 :=
    ChainComplex.next_nat_succ 0
  have hu' : ((KU.sc 1).g).hom u = 0 := by
    change (KU.d 1 ((ComplexShape.down ℕ).next 1)).hom u = 0
    exact Eq.mp
      (congrArg (fun j : ℕ => (KU.d 1 j).hom u = 0) hnext.symm) hu
  have hv' : ((KV.sc 1).g).hom v = 0 := by
    change (KV.d 1 ((ComplexShape.down ℕ).next 1)).hom v = 0
    exact Eq.mp
      (congrArg (fun j : ℕ => (KV.d 1 j).hom v = 0) hnext.symm) hv
  let qU : KU.cycles 1 := (KU.sc 1).cyclesMk u hu'
  let qV : KV.cycles 1 := (KV.sc 1).cyclesMk v hv'
  have hqU : (KU.iCycles 1).hom qU = u := (KU.sc 1).i_cyclesMk u hu'
  have hqV : (KV.iCycles 1).hom qV = v := (KV.sc 1).i_cyclesMk v hv'
  have hVclass : (KV.homologyπ 1).hom qV = 0 := by
    have hzero : Subsingleton (KV.homology 1) := by
      with_unfolding_all
        exact hVzero
    exact hzero.allEq _ _
  obtain ⟨d, hd⟩ :=
    (actual_cycle_class_zero_iff_boundary (TopCat.of (V : Set X)) qV).mp hVclass
  rw [hqV] at hd
  have hdiag : (φU.f 1).hom ((φL.f 1).hom b) =
      (φV.f 1).hom ((φR.f 1).hom b) := by
    have hf : fL ≫ fU = fR ≫ fV := by
      ext x
      rfl
    let F := (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}
    have hmaps : φL ≫ φU = φR ≫ φV := by
      change F.map fL ≫ F.map fU = F.map fR ≫ F.map fV
      rw [← F.map_comp, ← F.map_comp, hf]
    simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp,
      LinearMap.comp_apply] using
      congrArg (fun f : KI ⟶ K => (f.f 1).hom b) hmaps
  have hnatV2 :
      (K.d 2 1).hom ((φV.f 2).hom d) = (φV.f 1).hom ((KV.d 2 1).hom d) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
      congrArg (fun f : KV.X 2 ⟶ K.X 1 => f.hom d) (φV.comm 2 1)
  let W : K.X 2 := (φV.f 2).hom d - T
  have hW : (K.d 2 1).hom W = c - (φU.f 1).hom u := by
    rw [show W = (φV.f 2).hom d - T from rfl, map_sub, hnatV2, hd, hT]
    simp only [u, v, map_sub, map_add]
    rw [← hdiag]
    abel
  have hcyclemap :
      (K.iCycles 1).hom ((HomologicalComplex.cyclesMap φU 1).hom qU) =
        (φU.f 1).hom ((KU.iCycles 1).hom qU) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
      congrArg (fun f : KU.cycles 1 ⟶ K.X 1 => f.hom qU)
        (HomologicalComplex.cyclesMap_i φU 1)
  let qdiff : K.cycles 1 := q - (HomologicalComplex.cyclesMap φU 1).hom qU
  have hdiff :
      (K.iCycles 1).hom qdiff = c - (φU.f 1).hom u := by
    simp only [qdiff, map_sub, hcyclemap, hqU, c]
  have hdiffzero : (K.homologyπ 1).hom qdiff = 0 :=
    (actual_cycle_class_zero_iff_boundary X qdiff).mpr ⟨W, hW.trans hdiff.symm⟩
  have hclassmap :
      (H1Functor.map fU).hom ((KU.homologyπ 1).hom qU) =
        (K.homologyπ 1).hom ((HomologicalComplex.cyclesMap φU 1).hom qU) := by
    change (HomologicalComplex.homologyMap φU 1).hom
      ((KU.homologyπ 1).hom qU) = _
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
      congrArg (fun f : KU.cycles 1 ⟶ K.homology 1 => f.hom qU)
        (HomologicalComplex.homologyπ_naturality φU 1)
  refine ⟨(KU.homologyπ 1).hom qU, hclassmap.trans ?_⟩
  have hh : (K.homologyπ 1).hom q =
      (K.homologyπ 1).hom ((HomologicalComplex.cyclesMap φU 1).hom qU) :=
    sub_eq_zero.mp (by simpa only [qdiff, map_sub] using hdiffzero)
  exact hh.symm.trans hq

end KnotHolonomy.ProofExecution20261021.Task0304ActualH1CoverSurjection
