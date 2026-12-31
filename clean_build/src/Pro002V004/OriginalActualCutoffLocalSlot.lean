import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry

noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Pro002V004.OriginalActualCutoffLocalSlot
universe u v w a b c d
variable {P : Type u} [MeasurableSpace P]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {EL : Type a} [NormedAddCommGroup EL] [NormedSpace ℝ EL]
  {FL : Type b} [NormedAddCommGroup FL] [NormedSpace ℝ FL]

/-- The literal local rows required by the original physical contract.
They refer to the supplied global value, the supplied operator, the same
cutoff, and one sharp physical set. This is an internal conjunction, not
an additional assumption in the public V004 output. -/
def LocalRows (mu : Measure P) (value : X →L[ℝ] Lp F 2 mu)
    (P0 : X →L[ℝ] Lp F 2 mu) (chi : P → ℝ) (K : Set P)
    (Pi : EL →L[ℝ] FL) (sIn : X →L[ℝ] EL) (sOut : EL →L[ℝ] X)
    (tIn : Lp F 2 mu →L[ℝ] FL) (tOut : FL →L[ℝ] Lp F 2 mu)
    (readL : EL →L[ℝ] Lp F 2 mu) (readN : FL →L[ℝ] Lp F 2 mu)
    (Jg : X →L[ℝ] Lp F 2 mu) (Jh : EL →L[ℝ] Lp F 2 mu)
    (Dg : Lp F 2 mu →L[ℝ] FL) (Dh : Lp F 2 mu →L[ℝ] Lp F 2 mu) : Prop :=
  (∀ x, (fun p => Jg x p) =ᵐ[mu] K.indicator (fun p => value x p)) ∧
  (∀ x, (fun p => Jh x p) =ᵐ[mu] K.indicator (fun p => readL x p)) ∧
  (∀ x, (fun p => readL (sIn x) p) =ᵐ[mu] fun p => chi p • value x p) ∧
  (∀ x, (fun p => value (sOut x) p) =ᵐ[mu] fun p => chi p • readL x p) ∧
  (∀ f, (fun p => readN (tIn f) p) =ᵐ[mu] fun p => chi p • f p) ∧
  (∀ f, (fun p => tOut f p) =ᵐ[mu] fun p => chi p • readN f p) ∧
  (∀ x, (fun p => value (sOut (sIn x)) p) =ᵐ[mu]
    fun p => chi p ^ 2 • value x p) ∧
  (∀ f, (fun p => tOut (tIn f) p) =ᵐ[mu]
    fun p => chi p ^ 2 • f p) ∧
  (∀ x, tIn (P0 x) = Pi (sIn x) - Dg (Jg x)) ∧
  (∀ x, P0 (sOut x) = tOut (Pi x) + Dh (Jh x)) ∧
  IsCompactOperator Jg ∧ IsCompactOperator Jh

/-- A genuine returned native solution and the same target return give
all required local rows. The hypotheses are precisely the proved operator
identities of a physical retained body packet; none is inferred from a
formal parametrix alone. -/
theorem actual_return_and_same_cutoff_rows_make_the_local_slot
    (mu : Measure P) (value : X →L[ℝ] Lp F 2 mu)
    (P0 : X →L[ℝ] Lp F 2 mu) (chi : P → ℝ) (K : Set P)
    (M : X →L[ℝ] X) (MY : Lp F 2 mu →L[ℝ] Lp F 2 mu)
    (BS : X →L[ℝ] EL) (R : EL →L[ℝ] X)
    (T : Lp F 2 mu →L[ℝ] FL) (N : FL →L[ℝ] Lp F 2 mu)
    (Pi : EL →L[ℝ] FL) (J : X →L[ℝ] Lp F 2 mu)
    (D : Lp F 2 mu →L[ℝ] Lp F 2 mu)
    (hM : ∀ x, (fun p => value (M x) p) =ᵐ[mu] fun p => chi p • value x p)
    (hMY : ∀ f, (fun p => MY f p) =ᵐ[mu] fun p => chi p • f p)
    (hRBS : R.comp BS = M)
    (hNT : N.comp (T.comp MY) = MY)
    (hLeft : (T.comp MY).comp P0 = Pi.comp BS - (T.comp D).comp J)
    (hRight : P0.comp (M.comp R) = (MY.comp N).comp Pi + D.comp (J.comp R))
    (hJ : IsCompactOperator J)
    (hJRead : ∀ x, (fun p => J x p) =ᵐ[mu] K.indicator (fun p => value x p)) :
    LocalRows mu value P0 chi K Pi BS (M.comp R) (T.comp MY) (MY.comp N)
      (value.comp R) N J (J.comp R) (T.comp D) D := by
  have hRBSx (x : X) : R (BS x) = M x := congrArg (fun f => f x) hRBS
  have hNTx (f : Lp F 2 mu) : N (T (MY f)) = MY f := congrArg (fun g => g f) hNT
  refine ⟨hJRead, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hJ, hJ.comp_clm R⟩
  · intro x
    exact hJRead (R x)
  · intro x
    change (fun p => value (R (BS x)) p) =ᵐ[mu] _
    rw [hRBSx]
    exact hM x
  · intro x
    exact hM (R x)
  · intro f
    change (fun p => N (T (MY f)) p) =ᵐ[mu] _
    rw [hNTx]
    exact hMY f
  · intro f
    exact hMY (N f)
  · intro x
    change (fun p => value (M (R (BS x))) p) =ᵐ[mu] _
    rw [hRBSx]
    filter_upwards [hM (M x), hM x] with p h1 h2
    rw [h1, h2, smul_smul, pow_two]
  · intro f
    change (fun p => MY (N (T (MY f))) p) =ᵐ[mu] _
    rw [hNTx]
    filter_upwards [hMY (MY f), hMY f] with p h1 h2
    rw [h1, h2, smul_smul, pow_two]
  · intro x
    exact congrArg (fun g => g x) hLeft
  · intro x
    exact congrArg (fun g => g x) hRight

variable {EL' : Type c} [NormedAddCommGroup EL'] [NormedSpace ℝ EL']
  {FL' : Type d} [NormedAddCommGroup FL'] [NormedSpace ℝ FL']

/-- Transport all local rows by specified continuous linear equivalences.
Taking both equivalences to `ContinuousLinearEquiv.ulift` places the actual
type-zero body and end carriers in the public universe without changing
their maps, cutoffs, sharp sets, or either commutator. -/
theorem same_local_rows_transport_by_the_given_equivalences
    (mu : Measure P) (value : X →L[ℝ] Lp F 2 mu)
    (P0 : X →L[ℝ] Lp F 2 mu) (chi : P → ℝ) (K : Set P)
    (Pi : EL →L[ℝ] FL) (sIn : X →L[ℝ] EL) (sOut : EL →L[ℝ] X)
    (tIn : Lp F 2 mu →L[ℝ] FL) (tOut : FL →L[ℝ] Lp F 2 mu)
    (readL : EL →L[ℝ] Lp F 2 mu) (readN : FL →L[ℝ] Lp F 2 mu)
    (Jg : X →L[ℝ] Lp F 2 mu) (Jh : EL →L[ℝ] Lp F 2 mu)
    (Dg : Lp F 2 mu →L[ℝ] FL) (Dh : Lp F 2 mu →L[ℝ] Lp F 2 mu)
    (h : LocalRows mu value P0 chi K Pi sIn sOut tIn tOut readL readN Jg Jh Dg Dh)
    (ex : EL' ≃L[ℝ] EL) (ey : FL' ≃L[ℝ] FL) :
    LocalRows mu value P0 chi K
      (ey.symm.toContinuousLinearMap.comp (Pi.comp ex.toContinuousLinearMap))
      (ex.symm.toContinuousLinearMap.comp sIn) (sOut.comp ex.toContinuousLinearMap)
      (ey.symm.toContinuousLinearMap.comp tIn) (tOut.comp ey.toContinuousLinearMap)
      (readL.comp ex.toContinuousLinearMap) (readN.comp ey.toContinuousLinearMap)
      Jg (Jh.comp ex.toContinuousLinearMap) (ey.symm.toContinuousLinearMap.comp Dg) Dh := by
  rcases h with ⟨hJg,hJh,hsIn,hsOut,htIn,htOut,hsSquare,htSquare,hLeft,hRight,hJgc,hJhc⟩
  refine ⟨hJg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hJgc, hJhc.comp_clm ex.toContinuousLinearMap⟩
  · intro x
    exact hJh (ex x)
  · intro x
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using hsIn x
  · intro x
    exact hsOut (ex x)
  · intro f
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using htIn f
  · intro f
    exact htOut (ey f)
  · intro x
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using hsSquare x
  · intro f
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using htSquare f
  · intro x
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, map_sub] using congrArg ey.symm (hLeft x)
  · intro x
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using hRight (ex x)

/-- The two local compact defects remain the two conjugates of their
original defects. This transports the original pair rather than choosing
a new inverse or an unrelated finite-dimensional replacement. -/
theorem same_two_compact_defects_transport_by_the_given_equivalences
    (Pi : EL →L[ℝ] FL) (Ai Bi : FL →L[ℝ] EL)
    (hX : IsCompactOperator (ContinuousLinearMap.id ℝ EL - Ai.comp Pi))
    (hY : IsCompactOperator (ContinuousLinearMap.id ℝ FL - Pi.comp Bi))
    (ex : EL' ≃L[ℝ] EL) (ey : FL' ≃L[ℝ] FL) :
    let Pi' := ey.symm.toContinuousLinearMap.comp (Pi.comp ex.toContinuousLinearMap)
    let Ai' := ex.symm.toContinuousLinearMap.comp (Ai.comp ey.toContinuousLinearMap)
    let Bi' := ex.symm.toContinuousLinearMap.comp (Bi.comp ey.toContinuousLinearMap)
    ContinuousLinearMap.id ℝ EL' - Ai'.comp Pi' =
      ex.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ EL - Ai.comp Pi).comp ex.toContinuousLinearMap) ∧
    ContinuousLinearMap.id ℝ FL' - Pi'.comp Bi' =
      ey.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ FL - Pi.comp Bi).comp ey.toContinuousLinearMap) ∧
    IsCompactOperator (ContinuousLinearMap.id ℝ EL' - Ai'.comp Pi') ∧
    IsCompactOperator (ContinuousLinearMap.id ℝ FL' - Pi'.comp Bi') := by
  dsimp only
  have hEX : ContinuousLinearMap.id ℝ EL' -
      (ex.symm.toContinuousLinearMap.comp (Ai.comp ey.toContinuousLinearMap)).comp
        (ey.symm.toContinuousLinearMap.comp (Pi.comp ex.toContinuousLinearMap)) =
      ex.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ EL - Ai.comp Pi).comp ex.toContinuousLinearMap) := by
    ext x
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply,map_sub]
  have hEY : ContinuousLinearMap.id ℝ FL' -
      (ey.symm.toContinuousLinearMap.comp (Pi.comp ex.toContinuousLinearMap)).comp
        (ex.symm.toContinuousLinearMap.comp (Bi.comp ey.toContinuousLinearMap)) =
      ey.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ FL - Pi.comp Bi).comp ey.toContinuousLinearMap) := by
    ext x
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply,map_sub]
  refine ⟨hEX,hEY,?_,?_⟩
  · rw [hEX]
    exact (hX.comp_clm ex.toContinuousLinearMap).clm_comp ex.symm.toContinuousLinearMap
  · rw [hEY]
    exact (hY.comp_clm ey.toContinuousLinearMap).clm_comp ey.symm.toContinuousLinearMap

/-- An actual inverse on an end is the same inverse after carrier
transport, on both sides and with the two chosen inverses still equal. -/
theorem same_end_inverse_transports_on_both_sides
    (Pi : EL →L[ℝ] FL) (Ai Bi : FL →L[ℝ] EL)
    (hSame : Ai = Bi)
    (hLeft : Ai.comp Pi = ContinuousLinearMap.id ℝ EL)
    (hRight : Pi.comp Bi = ContinuousLinearMap.id ℝ FL)
    (ex : EL' ≃L[ℝ] EL) (ey : FL' ≃L[ℝ] FL) :
    let Pi' := ey.symm.toContinuousLinearMap.comp (Pi.comp ex.toContinuousLinearMap)
    let Ai' := ex.symm.toContinuousLinearMap.comp (Ai.comp ey.toContinuousLinearMap)
    let Bi' := ex.symm.toContinuousLinearMap.comp (Bi.comp ey.toContinuousLinearMap)
    Ai' = Bi' ∧ Ai'.comp Pi' = ContinuousLinearMap.id ℝ EL' ∧
      Pi'.comp Bi' = ContinuousLinearMap.id ℝ FL' := by
  dsimp only
  refine ⟨congrArg (fun A => ex.symm.toContinuousLinearMap.comp
    (A.comp ey.toContinuousLinearMap)) hSame,?_,?_⟩
  · ext x
    have hx := congrArg (fun A => A (ex x)) hLeft
    change Ai (Pi (ex x)) = ex x at hx
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearMap.id_apply,
      hx,ContinuousLinearEquiv.symm_apply_apply]
  · ext y
    have hy := congrArg (fun A => A (ey y)) hRight
    change Pi (Bi (ey y)) = ey y at hy
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearMap.id_apply,
      hy,ContinuousLinearEquiv.symm_apply_apply]

#print axioms actual_return_and_same_cutoff_rows_make_the_local_slot
#print axioms same_local_rows_transport_by_the_given_equivalences
#print axioms same_two_compact_defects_transport_by_the_given_equivalences
#print axioms same_end_inverse_transports_on_both_sides

end Pro002V004.OriginalActualCutoffLocalSlot
