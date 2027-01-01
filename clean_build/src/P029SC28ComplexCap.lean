import P029SC28ComplexAW

/-! Actual complex relative cap operation, with descent through both the
cochain coboundary quotient and the relative fundamental cycle quotient.
This extends the original rational DG01 proof to the exact PD12 complex
chain objects; no rational-span assumption on the complex cocycle is used. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.ComplexCap
open DG01

abbrev relC (P : TopPair.{0}) := (TopPair.toSSetPair.obj P).chainComplex CurrentCoefficients.ccCoeff
abbrev pairπ (P : TopPair.{0}) (k : ℕ) := ((TopPair.toSSetPair.obj P).chainComplexπ CurrentCoefficients.ccCoeff).f k

abbrev relativeAW (P : TopPair.{0}) (p q : ℕ)
    (A : (relC P).X p ⟶ CurrentCoefficients.ccCoeff) :
    (relC P).X (p+q) ⟶ (awCChains P.right).X q := PD12.complexRelativeAWChains P p q A

theorem relativeAW_π (P : TopPair.{0}) (p q : ℕ)
    (A : (relC P).X p ⟶ CurrentCoefficients.ccCoeff) :
    pairπ P (p+q) ≫ relativeAW P p q A = complexAW P.right p q (pairπ P p ≫ A) :=
  PD12.complexRelativeAWChains_π P p q A

theorem pairπ_epi (P : TopPair.{0}) (k : ℕ) : Epi (pairπ P k) := by
  let G := (evaluation (ModuleCat.{0} ℂ) (SSetPair.{0} ⥤ ChainComplex (ModuleCat.{0} ℂ) ℕ)).obj CurrentCoefficients.ccCoeff ⋙
    (evaluation SSetPair.{0} (ChainComplex (ModuleCat.{0} ℂ) ℕ)).obj (TopPair.toSSetPair.obj P) ⋙
    HomologicalComplex.eval (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) k
  change Epi (G.map (cokernel.π _))
  infer_instance

@[simp] theorem aw_zero (X : TopCat.{0}) (p q : ℕ) :
    complexAW X p q 0 = 0 := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro s
  rw [complexAW_simplex]
  simp

theorem pairπ_boundary (P : TopPair.{0}) (i j : ℕ) :
    (awCChains P.right).d i j ≫ pairπ P j = pairπ P i ≫ (relC P).d i j :=
  (((TopPair.toSSetPair.obj P).chainComplexπ CurrentCoefficients.ccCoeff).comm i j).symm
theorem relLeibniz21 (P : TopPair.{0}) (A : (relC P).X 2 ⟶ CurrentCoefficients.ccCoeff) :
    (relC P).d 4 3 ≫ relativeAW P 2 1 A =
    relativeAW P 3 1 ((relC P).d 3 2 ≫ A) +
      (relativeAW P 2 2 A ≫ (awCChains P.right).d 2 1) := by
  letI := pairπ_epi P 4
  apply (cancel_epi (pairπ P 4)).mp
  rw [←Category.assoc (pairπ P 4) ((relC P).d 4 3),←pairπ_boundary P 4 3,Category.assoc,relativeAW_π P 2 1 A]
  rw [Preadditive.comp_add,relativeAW_π P 3 1 _,←Category.assoc (pairπ P 4) (relativeAW P 2 2 A),relativeAW_π P 2 2 A]
  have h : (awCChains P.right).d 3 2 ≫ pairπ P 2 ≫ A = pairπ P 3 ≫ (relC P).d 3 2 ≫ A := by
    simpa only [Category.assoc] using congrArg (fun t => t ≫ A) (pairπ_boundary P 3 2)
  rw [awLeibniz21,h]

theorem relLeibniz22 (P : TopPair.{0}) (A : (relC P).X 2 ⟶ CurrentCoefficients.ccCoeff) :
    (relC P).d 5 4 ≫ relativeAW P 2 2 A =
    relativeAW P 3 2 ((relC P).d 3 2 ≫ A) +
      (relativeAW P 2 3 A ≫ (awCChains P.right).d 3 2) := by
  letI := pairπ_epi P 5
  apply (cancel_epi (pairπ P 5)).mp
  rw [←Category.assoc (pairπ P 5) ((relC P).d 5 4),←pairπ_boundary P 5 4,Category.assoc,relativeAW_π P 2 2 A]
  rw [Preadditive.comp_add,relativeAW_π P 3 2 _,←Category.assoc (pairπ P 5) (relativeAW P 2 3 A),relativeAW_π P 2 3 A]
  have h : (awCChains P.right).d 3 2 ≫ pairπ P 2 ≫ A = pairπ P 3 ≫ (relC P).d 3 2 ≫ A := by
    simpa only [Category.assoc] using congrArg (fun t => t ≫ A) (pairπ_boundary P 3 2)
  rw [awLeibniz22,h]

theorem relLeibniz12 (P : TopPair.{0}) (A : (relC P).X 1 ⟶ CurrentCoefficients.ccCoeff) :
    (relC P).d 4 3 ≫ relativeAW P 1 2 A =
    relativeAW P 2 2 ((relC P).d 2 1 ≫ A) -
      (relativeAW P 1 3 A ≫ (awCChains P.right).d 3 2) := by
  letI := pairπ_epi P 4
  apply (cancel_epi (pairπ P 4)).mp
  rw [←Category.assoc (pairπ P 4) ((relC P).d 4 3),←pairπ_boundary P 4 3,Category.assoc,relativeAW_π P 1 2 A]
  rw [Preadditive.comp_sub,relativeAW_π P 2 2 _,←Category.assoc (pairπ P 4) (relativeAW P 1 3 A),relativeAW_π P 1 3 A]
  have h : (awCChains P.right).d 2 1 ≫ pairπ P 1 ≫ A = pairπ P 2 ≫ (relC P).d 2 1 ≫ A := by
    simpa only [Category.assoc] using congrArg (fun t => t ≫ A) (pairπ_boundary P 2 1)
  rw [awLeibniz12,h]


theorem aw_sub (X : TopCat.{0}) (p q : ℕ) (A B : (awCChains X).X p ⟶ CurrentCoefficients.ccCoeff) :
    complexAW X p q (A-B) = complexAW X p q A - complexAW X p q B := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro s
  rw [Preadditive.comp_sub]
  simp only [complexAW_simplex,Preadditive.sub_comp,Preadditive.comp_sub]

@[simp] theorem relAW_zero (P : TopPair.{0}) (p q : ℕ) : relativeAW P p q 0 = 0 := by
  letI := pairπ_epi P (p+q)
  apply (cancel_epi (pairπ P (p+q))).mp
  rw [relativeAW_π]
  simp

theorem relAW_sub (P : TopPair.{0}) (p q : ℕ) (A B : (relC P).X p ⟶ CurrentCoefficients.ccCoeff) :
    relativeAW P p q (A-B) = relativeAW P p q A - relativeAW P p q B := by
  letI := pairπ_epi P (p+q)
  apply (cancel_epi (pairπ P (p+q))).mp
  simp only [Preadditive.comp_sub,relativeAW_π,aw_sub]

theorem cap22_cycle (P : TopPair.{0}) (a : (relC P).X 2 ⟶ CurrentCoefficients.ccCoeff)
    (ha : (relC P).d 3 2 ≫ a = 0) (z : (relC P).X 4) (hz : (relC P).d 4 3 z = 0) :
    (awCChains P.right).d 2 1 (relativeAW P 2 2 a z) = 0 := by
  have h := ConcreteCategory.congr_hom (relLeibniz21 P a) z
  change relativeAW P 2 1 a ((relC P).d 4 3 z) = relativeAW P 3 1 ((relC P).d 3 2 ≫ a) z +
    (awCChains P.right).d 2 1 (relativeAW P 2 2 a z) at h
  simpa [ha,hz] using h.symm

theorem cap22_homologous (P : TopPair.{0}) (a : (relC P).X 2 ⟶ CurrentCoefficients.ccCoeff)
    (ha : (relC P).d 3 2 ≫ a = 0) (c : (relC P).X 5) :
    (awCChains P.right).d 3 2 (relativeAW P 2 3 a c) =
      relativeAW P 2 2 a ((relC P).d 5 4 c) := by
  have h := ConcreteCategory.congr_hom (relLeibniz22 P a) c
  change relativeAW P 2 2 a ((relC P).d 5 4 c) = relativeAW P 3 2 ((relC P).d 3 2 ≫ a) c +
    (awCChains P.right).d 3 2 (relativeAW P 2 3 a c) at h
  simpa [ha] using h.symm

theorem cap22_cohomologous (P : TopPair.{0}) (b : (relC P).X 1 ⟶ CurrentCoefficients.ccCoeff)
    (z : (relC P).X 4) (hz : (relC P).d 4 3 z = 0) :
    (awCChains P.right).d 3 2 (relativeAW P 1 3 b z) =
      relativeAW P 2 2 ((relC P).d 2 1 ≫ b) z := by
  have h := ConcreteCategory.congr_hom (relLeibniz12 P b) z
  change relativeAW P 1 2 b ((relC P).d 4 3 z) = relativeAW P 2 2 ((relC P).d 2 1 ≫ b) z -
    (awCChains P.right).d 3 2 (relativeAW P 1 3 b z) at h
  exact (sub_eq_zero.mp (by simpa [hz] using h.symm)).symm

def cyclass (K : ChainComplex (ModuleCat.{0} ℂ) ℕ) (a : K.X 2) (ha : (K.d 2 1).hom a = 0) : K.homology 2 :=
  (K.homologyπ 2).hom (K.moduleCatCyclesMk a 1 (by simp) ha)

abbrev dualC (P : TopPair.{0}) := (TauCeti.ChainComplex.linearYonedaFunctor ℂ CurrentCoefficients.ccCoeff).obj (Opposite.op (relC P))

def relCoclass (P : TopPair.{0}) (a : (dualC P).X 2) (ha : ((dualC P).d 2 3).hom a = 0) :=
  ((dualC P).homologyπ 2).hom ((dualC P).moduleCatCyclesMk a 3 (by simp) ha)
def relCy4 (P : TopPair.{0}) (z : (relC P).X 4) (hz : ((relC P).d 4 3).hom z = 0) :=
  ((relC P).homologyπ 4).hom ((relC P).moduleCatCyclesMk z 3 (by simp) hz)
def capped (P : TopPair.{0}) (a : (dualC P).X 2) (ha : ((dualC P).d 2 3).hom a = 0)
    (z : (relC P).X 4) (hz : ((relC P).d 4 3).hom z = 0) : (awCChains P.right).homology 2 :=
  cyclass _ (relativeAW P 2 2 a z) (cap22_cycle P a ha z hz)

/-- The original degree-(2,4) complex cap respects both quotient relations,
rather than choosing a preferred cocycle or fundamental-cycle representative. -/
theorem capped_eq (P : TopPair.{0}) (a b : (dualC P).X 2)
    (ha : ((dualC P).d 2 3).hom a = 0) (hb : ((dualC P).d 2 3).hom b = 0)
    (z w : (relC P).X 4) (hz : ((relC P).d 4 3).hom z = 0) (hw : ((relC P).d 4 3).hom w = 0)
    (hco : relCoclass P a ha = relCoclass P b hb) (hcy : relCy4 P z hz = relCy4 P w hw) :
    capped P a ha z hz = capped P b hb w hw := by
  obtain ⟨B,hB⟩ := ((dualC P).moduleCat_homologyπ_eq_iff (n := 2) (m := 1) (by simp) _ _).mp hco
  obtain ⟨Z,hZ⟩ := ((relC P).moduleCat_homologyπ_eq_iff (n := 4) (m := 5) (by simp) _ _).mp hcy
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk] at hB hZ
  change (relC P).d 2 1 ≫ B = a - b at hB
  change (relC P).d 5 4 Z = z - w at hZ
  apply ((awCChains P.right).moduleCat_homologyπ_eq_iff (n := 2) (m := 3) (by simp) _ _).mpr
  refine ⟨relativeAW P 1 3 B z + relativeAW P 2 3 b Z,?_⟩
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk,map_add]
  rw [cap22_cohomologous P B z hz,cap22_homologous P b hb Z,hB,hZ,relAW_sub,map_sub]
  change (relativeAW P 2 2 a z - relativeAW P 2 2 b z) +
    (relativeAW P 2 2 b z - relativeAW P 2 2 b w) = _
  abel

private theorem coReps (P : TopPair.{0}) (A : (dualC P).homology 2) :
    ∃ a, ∃ h, relCoclass P a h = A :=
  (dualC P).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) A
private theorem cyReps (P : TopPair.{0}) (Z : (relC P).homology 4) :
    ∃ z, ∃ h, relCy4 P z h = Z :=
  (relC P).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) Z

def capH24 (P : TopPair.{0}) (A : (dualC P).homology 2) (Z : (relC P).homology 4) :
    (awCChains P.right).homology 2 :=
  capped P (coReps P A).choose (coReps P A).choose_spec.choose
    (cyReps P Z).choose (cyReps P Z).choose_spec.choose

theorem capH24_representatives (P : TopPair.{0}) (a : (dualC P).X 2)
    (ha : ((dualC P).d 2 3).hom a = 0) (z : (relC P).X 4) (hz : ((relC P).d 4 3).hom z = 0) :
    capH24 P (relCoclass P a ha) (relCy4 P z hz) = capped P a ha z hz := by
  apply capped_eq P
  · exact (coReps P _).choose_spec.choose_spec
  · exact (cyReps P _).choose_spec.choose_spec

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.ComplexCap
