import KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeMayerVietoris
import KnotHolonomy.Unknotting.SphereChart
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Tactic.Linarith

/-!
A fixed Type0 integral hemisphere comparison on the unit sphere of E3 x R
with the DEFAULT PRODUCT SUP NORM. The sole public theorem takes literal
signed three-chain boundaries and a literal full four-chain boundary, and
returns zero for the actual absolute overlap two-cycle class.

This is an authorized pre-registration development draft. No native Lean
execution is authorized until the Root whole-model gate and registration.
No original filling geometry or shuffle product is postulated here.
-/

noncomputable section
open CategoryTheory Limits AlgebraicTopology Opposite
open HomologicalComplex
open scoped Simplicial
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricChains
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmallUnionExcision
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmallPairBridge
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmallRelativeComparison
open KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeMayerVietoris
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261021.Task0304SupSphereSignedMVZero

private abbrev R : ModuleCat.{0} ℤ := integerCoefficient.{0}
private abbrev Ch := ChainComplex (ModuleCat.{0} ℤ) ℕ
private abbrev X : Type :=
  {x : KnotHolonomy.Unknotting.SphereChart.E3 × ℝ // ‖x‖ = 1}
private def U : Set X := {x | -(1 / 2 : ℝ) < x.val.2}
private def V : Set X := {x | x.val.2 < (1 / 2 : ℝ)}
private abbrev CX : Ch := actualChains X
private abbrev CU : Ch := actualChains ↥U
private abbrev CV : Ch := actualChains ↥V
private abbrev CO : Ch := actualChains ↥(U ∩ V)
private def iu : C(↥U, X) := ⟨Subtype.val, continuous_subtype_val⟩
private def iv : C(↥V, X) := ⟨Subtype.val, continuous_subtype_val⟩
private def ku : C(↥(U ∩ V), ↥U) :=
  ⟨fun x => ⟨x.val, x.property.1⟩,
    continuous_subtype_val.subtype_mk (fun x => x.property.1)⟩
private def kv : C(↥(U ∩ V), ↥V) :=
  ⟨fun x => ⟨x.val, x.property.2⟩,
    continuous_subtype_val.subtype_mk (fun x => x.property.2)⟩
private abbrev iU : CU ⟶ CX := actualChainMap iu
private abbrev iV : CV ⟶ CX := actualChainMap iv
private abbrev kU : CO ⟶ CU := actualChainMap ku
private abbrev kV : CO ⟶ CV := actualChainMap kv

private theorem open_U : IsOpen U := by
  unfold U
  exact isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)

private theorem open_V : IsOpen V := by
  unfold V
  exact isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const

private theorem cover_UV : U ∪ V = Set.univ := by
  ext x
  simp only [Set.mem_union, U, V, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  by_cases h : x.val.2 < (1 / 2 : ℝ)
  · exact Or.inr h
  · exact Or.inl (by linarith)

private abbrev Q : SSet.{0} := actualSingularSet X
private abbrev C : Q.Subcomplex := actualSingularImage X U
private abbrev D : Q.Subcomplex := actualSingularImage X V
private abbrev O : Q.Subcomplex := C ⊓ D
private abbrev W : Q.Subcomplex := C ⊔ D
private abbrev F : SSet.{0} ⥤ Ch :=
  (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj R
private abbrev K (E : Q.Subcomplex) : Ch := F.obj E.toSSet
private abbrev P (E : Q.Subcomplex) : SSetPair.{0} := imageRelativePair Q E ⊥
private abbrev L (E : Q.Subcomplex) : Ch := (P E).chainComplex R
private abbrev q (E : Q.Subcomplex) : K E ⟶ L E := (P E).chainComplexπ R
private abbrev rel {E H : Q.Subcomplex} (h : E ≤ H) : L E ⟶ L H :=
  SSetPair.chainComplexMap (imageRelativeMap (⊥ : Q.Subcomplex) h) R
private abbrev inc {E H : Q.Subcomplex} (h : E ≤ H) : K E ⟶ K H :=
  F.map (SSet.Subcomplex.homOfLE h)
private abbrev S : ShortComplex Ch := imageRelativeMVRow Q C D ⊥
private theorem hS : S.ShortExact := imageRelativeMVRow_shortExact Q C D ⊥

private theorem q_natural {E H : Q.Subcomplex} (h : E ≤ H) :
    inc h ≫ q H = q E ≫ rel h :=
  ((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℤ)).app R).naturality
    (imageRelativeMap (⊥ : Q.Subcomplex) h)

private def eUs : actualSingularSet ↥U ⟶ C.toSSet := actualSingularImageFactor X U
private def eVs : actualSingularSet ↥V ⟶ D.toSSet := actualSingularImageFactor X V
private def eOs : actualSingularSet ↥(U ∩ V) ⟶ O.toSSet :=
  actualSingularImageFactor X (U ∩ V) ≫
    (SSet.Subcomplex.eqToIso (actualSingularImage_inf X U V).symm).hom
private abbrev eU : CU ⟶ K C := F.map eUs
private abbrev eV : CV ⟶ K D := F.map eVs
private abbrev eO : CO ⟶ K O := F.map eOs
private abbrev jU : K C ⟶ K W := inc (le_sup_left : C ≤ W)
private abbrev jV : K D ⟶ K W := inc (le_sup_right : D ≤ W)
private abbrev aU : K O ⟶ K C := inc (inf_le_left : O ≤ C)
private abbrev aV : K O ⟶ K D := inc (inf_le_right : O ≤ D)
private abbrev pU : L O ⟶ L C := rel (inf_le_left : O ≤ C)
private abbrev pV : L O ⟶ L D := rel (inf_le_right : O ≤ D)
private abbrev sU : L C ⟶ L W := rel (le_sup_left : C ≤ W)
private abbrev sV : L D ⟶ L W := rel (le_sup_right : D ≤ W)
private abbrev tU : CU ⟶ L C := eU ≫ q C
private abbrev tV : CV ⟶ L D := eV ≫ q D
private abbrev tO : CO ⟶ L O := eO ≫ q O
private abbrev I : K W ⟶ CX := actualSmallInclusion X U V

private theorem eO_aU : eO ≫ aU = kU ≫ eU := by
  have hs : eOs ≫ SSet.Subcomplex.homOfLE (inf_le_left : O ≤ C) =
      TopCat.toSSet.map (TopCat.ofHom ku) ≫ eUs := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    apply ULift.ext
    exact TopCat.ext (fun _ => rfl)
  change F.map eOs ≫ F.map (SSet.Subcomplex.homOfLE (inf_le_left : O ≤ C)) =
    F.map (TopCat.toSSet.map (TopCat.ofHom ku)) ≫ F.map eUs
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg F.map hs

private theorem eO_aV : eO ≫ aV = kV ≫ eV := by
  have hs : eOs ≫ SSet.Subcomplex.homOfLE (inf_le_right : O ≤ D) =
      TopCat.toSSet.map (TopCat.ofHom kv) ≫ eVs := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    apply ULift.ext
    exact TopCat.ext (fun _ => rfl)
  change F.map eOs ≫ F.map (SSet.Subcomplex.homOfLE (inf_le_right : O ≤ D)) =
    F.map (TopCat.toSSet.map (TopCat.ofHom kv)) ≫ F.map eVs
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg F.map hs

private theorem eU_full : eU ≫ jU ≫ I = iU := by
  change F.map eUs ≫ F.map (SSet.Subcomplex.homOfLE (le_sup_left : C ≤ W)) ≫
      F.map W.ι = F.map (TopCat.toSSet.map (TopCat.ofHom iu))
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

private theorem eV_full : eV ≫ jV ≫ I = iV := by
  change F.map eVs ≫ F.map (SSet.Subcomplex.homOfLE (le_sup_right : D ≤ W)) ≫
      F.map W.ι = F.map (TopCat.toSSet.map (TopCat.ofHom iv))
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

private theorem tO_pU : kU ≫ tU = tO ≫ pU := by
  change kU ≫ (eU ≫ q C) = (eO ≫ q O) ≫ pU
  rw [← Category.assoc, ← eO_aU, Category.assoc, q_natural]
  simp only [Category.assoc]

private theorem tO_pV : kV ≫ tV = tO ≫ pV := by
  change kV ≫ (eV ≫ q D) = (eO ≫ q O) ≫ pV
  rw [← Category.assoc, ← eO_aV, Category.assoc, q_natural]
  simp only [Category.assoc]

private theorem tU_sum : tU ≫ sU = eU ≫ jU ≫ q W := by
  change (eU ≫ q C) ≫ sU = eU ≫ jU ≫ q W
  rw [Category.assoc, ← q_natural]

private theorem tV_sum : tV ≫ sV = eV ≫ jV ≫ q W := by
  change (eV ≫ q D) ≫ sV = eV ≫ jV ≫ q W
  rw [Category.assoc, ← q_natural]

private instance eOs_iso : IsIso eOs := by
  haveI := actualSingularImageFactor_isIso X (U ∩ V)
  dsimp only [eOs]
  infer_instance

private instance eO_iso : IsIso eO := by
  dsimp only [eO]
  infer_instance

private instance qO_iso : IsIso (q O) := by
  haveI : (P O).left.HasDimensionLT 0 := by
    change SSet.HasDimensionLT (O ⊓ (⊥ : Q.Subcomplex)).toSSet 0
    simpa only [inf_bot_eq] using
      (inferInstance : SSet.HasDimensionLT (⊥ : Q.Subcomplex).toSSet 0)
  change IsIso ((P O).chainComplexπ R)
  infer_instance

private instance tO_iso : IsIso tO := by
  dsimp only [tO]
  infer_instance

/-- Literal signed hemisphere boundaries whose full sum is a four-boundary
force the actual integral overlap two-cycle to have zero absolute class.
This theorem supplies no geometry, filling chain, or shuffle product. -/
theorem actual_supSphere_signedMV_overlap_h2_zero :
    let X : Type :=
      {x : KnotHolonomy.Unknotting.SphereChart.E3 × ℝ // ‖x‖ = 1}
    let U : Set X := {x | -(1 / 2 : ℝ) < x.val.2}
    let V : Set X := {x | x.val.2 < (1 / 2 : ℝ)}
    let R : ModuleCat.{0} ℤ := integerCoefficient.{0}
    let CX := actualChains X
    let CU := actualChains ↥U
    let CV := actualChains ↥V
    let CO := actualChains ↥(U ∩ V)
    let iU : CU ⟶ CX := actualChainMap
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X))
    let iV : CV ⟶ CX := actualChainMap
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, X))
    let kU : CO ⟶ CU := actualChainMap
      (⟨fun x => ⟨x.val, x.property.1⟩,
        continuous_subtype_val.subtype_mk (fun x => x.property.1)⟩ :
          C(↥(U ∩ V), ↥U))
    let kV : CO ⟶ CV := actualChainMap
      (⟨fun x => ⟨x.val, x.property.2⟩,
        continuous_subtype_val.subtype_mk (fun x => x.property.2)⟩ :
          C(↥(U ∩ V), ↥V))
    ∀ (ZU : R ⟶ CU.X 3) (ZV : R ⟶ CV.X 3)
        (G : R ⟶ CO.cycles 2) (C4 : R ⟶ CX.X 4),
      ZU ≫ CU.d 3 2 = -(G ≫ CO.iCycles 2 ≫ kU.f 2) →
      ZV ≫ CV.d 3 2 =  (G ≫ CO.iCycles 2 ≫ kV.f 2) →
      ZU ≫ iU.f 3 + ZV ≫ iV.f 3 = C4 ≫ CX.d 4 3 →
      G ≫ CO.homologyπ 2 = 0 := by
  change ∀ (ZU : R ⟶ CU.X 3) (ZV : R ⟶ CV.X 3)
      (G : R ⟶ CO.cycles 2) (C4 : R ⟶ CX.X 4),
    ZU ≫ CU.d 3 2 = -(G ≫ CO.iCycles 2 ≫ kU.f 2) →
    ZV ≫ CV.d 3 2 =  (G ≫ CO.iCycles 2 ≫ kV.f 2) →
    ZU ≫ iU.f 3 + ZV ≫ iV.f 3 = C4 ≫ CX.d 4 3 →
    G ≫ CO.homologyπ 2 = 0
  intro ZU ZV G C4 hU hV hfill
  let g : R ⟶ CO.X 2 := G ≫ CO.iCycles 2
  let zSmall : R ⟶ (K W).X 3 :=
    ZU ≫ eU.f 3 ≫ jU.f 3 + ZV ≫ eV.f 3 ≫ jV.f 3
  have hfillSmall : zSmall ≫ I.f 3 = C4 ≫ CX.d 4 3 := by
    calc
      zSmall ≫ I.f 3 = ZU ≫ iU.f 3 + ZV ≫ iV.f 3 := by
        dsimp only [zSmall]
        simp only [Preadditive.add_comp, Category.assoc,
          ← HomologicalComplex.comp_f, eU_full, eV_full]
      _ = C4 ≫ CX.d 4 3 := hfill
  haveI : Mono (I.f 2) :=
    (ModuleCat.mono_iff_injective _).2
      (actualSmallInclusion_degree_injective X U V 2)
  have hzSmall : zSmall ≫ (K W).d 3 2 = 0 := by
    apply (cancel_mono (I.f 2)).1
    rw [Category.assoc, ← I.comm 3 2, ← Category.assoc, hfillSmall,
      Category.assoc, HomologicalComplex.d_comp_d, comp_zero, zero_comp]
  let smallClass : R ⟶ (K W).homology 3 :=
    (K W).liftCycles zSmall 2 (by simp) hzSmall ≫ (K W).homologyπ 3
  have hfullClass :
      CX.liftCycles (zSmall ≫ I.f 3) 2 (by simp)
        (by rw [hfillSmall, Category.assoc, HomologicalComplex.d_comp_d, comp_zero]) ≫
        CX.homologyπ 3 = 0 :=
    HomologicalComplex.liftCycles_homologyπ_eq_zero_of_boundary
      CX (zSmall ≫ I.f 3) 2 (by simp) C4 hfillSmall
  have hsmallMap : smallClass ≫ homologyMap I 3 = 0 := by
    dsimp only [smallClass]
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
      ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap]
    exact hfullClass
  haveI : IsIso (homologyMap I 3) :=
    actualSmallInclusion_positive_homologyMap_isIso X U V open_U open_V cover_UV 2
  have hsmallZero : smallClass = 0 := by
    apply (cancel_mono (homologyMap I 3)).1
    simpa only [zero_comp] using hsmallMap
  let x3 : R ⟶ S.X₃.X 3 := zSmall ≫ (q W).f 3
  let x2 : R ⟶ S.X₂.X 3 :=
    ZU ≫ tU.f 3 ≫ (biprod.inl : L C ⟶ L C ⊞ L D).f 3 +
      ZV ≫ tV.f 3 ≫ (biprod.inr : L D ⟶ L C ⊞ L D).f 3
  let x1 : R ⟶ S.X₁.X 2 := -(g ≫ tO.f 2)
  have hx3 : x3 ≫ S.X₃.d 3 2 = 0 := by
    change (zSmall ≫ (q W).f 3) ≫ (L W).d 3 2 = 0
    rw [Category.assoc, (q W).comm 3 2, ← Category.assoc, hzSmall, zero_comp]
  have hx2 : x2 ≫ S.g.f 3 = x3 := by
    change x2 ≫ (biprod.desc sU sV).f 3 = x3
    calc
      x2 ≫ (biprod.desc sU sV).f 3 =
          ZU ≫ (tU ≫ sU).f 3 + ZV ≫ (tV ≫ sV).f 3 := by
        simp [x2, Preadditive.add_comp, Category.assoc, HomologicalComplex.comp_f]
      _ = x3 := by
        rw [tU_sum, tV_sum]
        simp only [x3, zSmall, HomologicalComplex.comp_f,
          Preadditive.add_comp, Category.assoc]
  have hbU : ZU ≫ tU.f 3 ≫ (L C).d 3 2 = -(g ≫ tO.f 2 ≫ pU.f 2) := by
    calc
      ZU ≫ tU.f 3 ≫ (L C).d 3 2 = (ZU ≫ CU.d 3 2) ≫ tU.f 2 := by
        rw [tU.comm 3 2, Category.assoc]
      _ = -(g ≫ kU.f 2 ≫ tU.f 2) := by
        rw [hU]
        simp only [g, Preadditive.neg_comp, Category.assoc]
      _ = -(g ≫ tO.f 2 ≫ pU.f 2) := by
        rw [← HomologicalComplex.comp_f, tO_pU, HomologicalComplex.comp_f]
  have hbV : ZV ≫ tV.f 3 ≫ (L D).d 3 2 = g ≫ tO.f 2 ≫ pV.f 2 := by
    calc
      ZV ≫ tV.f 3 ≫ (L D).d 3 2 = (ZV ≫ CV.d 3 2) ≫ tV.f 2 := by
        rw [tV.comm 3 2, Category.assoc]
      _ = g ≫ kV.f 2 ≫ tV.f 2 := by
        rw [hV]
        simp only [g, Category.assoc]
      _ = g ≫ tO.f 2 ≫ pV.f 2 := by
        rw [← HomologicalComplex.comp_f, tO_pV, HomologicalComplex.comp_f]
  have hx1 : x1 ≫ S.f.f 2 = x2 ≫ S.X₂.d 3 2 := by
    apply HomologicalComplex.biprodX_ext_to
    · change (x1 ≫ (biprod.lift pU (-pV)).f 2) ≫
          (biprod.fst : L C ⊞ L D ⟶ L C).f 2 =
        (x2 ≫ (L C ⊞ L D).d 3 2) ≫
          (biprod.fst : L C ⊞ L D ⟶ L C).f 2
      simp only [Category.assoc, HomologicalComplex.biprod_lift_fst_f]
      rw [← (biprod.fst : L C ⊞ L D ⟶ L C).comm 3 2]
      simpa [x1, x2, Category.assoc, Preadditive.add_comp] using hbU.symm
    · change (x1 ≫ (biprod.lift pU (-pV)).f 2) ≫
          (biprod.snd : L C ⊞ L D ⟶ L D).f 2 =
        (x2 ≫ (L C ⊞ L D).d 3 2) ≫
          (biprod.snd : L C ⊞ L D ⟶ L D).f 2
      simp only [Category.assoc, HomologicalComplex.biprod_lift_snd_f]
      rw [← (biprod.snd : L C ⊞ L D ⟶ L D).comm 3 2]
      simpa [x1, x2, Category.assoc, Preadditive.add_comp] using hbV.symm
  have hx1cycle : x1 ≫ S.X₁.d 2 1 = 0 := by
    change (-(g ≫ tO.f 2)) ≫ (L O).d 2 1 = 0
    calc
      (-(g ≫ tO.f 2)) ≫ (L O).d 2 1 = -(g ≫ tO.f 2 ≫ (L O).d 2 1) := by
        simp only [Preadditive.neg_comp, Category.assoc]
      _ = -((G ≫ CO.iCycles 2 ≫ CO.d 2 1) ≫ tO.f 1) := by
        rw [tO.comm 2 1]
        simp only [g, Category.assoc]
      _ = 0 := by simp only [HomologicalComplex.iCycles_d,
        comp_zero, zero_comp, neg_zero]
  have hx3Class :
      S.X₃.liftCycles x3 2 (by simp) hx3 ≫ S.X₃.homologyπ 3 = 0 := by
    have hnat : smallClass ≫ homologyMap (q W) 3 =
        S.X₃.liftCycles x3 2 (by simp) hx3 ≫ S.X₃.homologyπ 3 := by
      dsimp only [smallClass]
      rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
        ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap]
      rfl
    rw [hsmallZero, zero_comp] at hnat
    exact hnat.symm
  have hdelta :
      (S.X₃.liftCycles x3 2 (by simp) hx3 ≫ S.X₃.homologyπ 3) ≫
          hS.δ 3 2 (by rfl) =
        S.X₁.liftCycles x1 1 (by simp) hx1cycle ≫ S.X₁.homologyπ 2 := by
    simpa only [Category.assoc] using
      hS.δ_eq 3 2 (by rfl) x3 hx3 x2 hx2 x1 hx1 1 (by simp)
  rw [hx3Class, zero_comp] at hdelta
  have hnegativeLift : S.X₁.liftCycles x1 1 (by simp) hx1cycle =
      -(G ≫ cyclesMap tO 2) := by
    change (L O).liftCycles (-(g ≫ tO.f 2)) 1 (by simp) hx1cycle =
      -(G ≫ cyclesMap tO 2)
    apply (cancel_mono ((L O).iCycles 2)).1
    simp [x1, g, Category.assoc, Preadditive.neg_comp,
      HomologicalComplex.cyclesMap_i]
  have hnegativeClass : (-(G ≫ cyclesMap tO 2)) ≫ S.X₁.homologyπ 2 = 0 := by
    rw [← hnegativeLift]
    exact hdelta.symm
  change (-(G ≫ cyclesMap tO 2)) ≫ (L O).homologyπ 2 = 0 at hnegativeClass
  have hGmapped : (G ≫ CO.homologyπ 2) ≫ homologyMap tO 2 = 0 := by
    apply neg_eq_zero.mp
    simpa only [Preadditive.neg_comp, Category.assoc,
      HomologicalComplex.homologyπ_naturality] using hnegativeClass
  haveI : IsIso (homologyMap tO 2) := by infer_instance
  apply (cancel_mono (homologyMap tO 2)).1
  simpa only [zero_comp] using hGmapped

end KnotHolonomy.ProofExecution20261021.Task0304SupSphereSignedMVZero
