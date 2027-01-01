import SC25TopDimensionCochains
import P029ActualSC28Consumer

universe uRaw36

/-! The original DR04 isomorphism transfers top-degree detection to the
actual relative forms. A single closed form with nonzero original cycle
evaluation then spans modulo an actual relative differential. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open SC01 SC20Actual CurrentCoefficients
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn
local instance (k : ℕ) : AddCommGroup ↥(Cycles (dRel x d n hn) k) :=
  (Cycles (dRel x d n hn) k).addCommGroup
local instance (k : ℕ) : Module ℂ ↥(Cycles (dRel x d n hn) k) :=
  (Cycles (dRel x d n hn) k).module

abbrev topFormClass (a : Cycles (dRel x d n hn) 4) : HRel x d n hn 4 :=
  (Boundaries (dRel x d n hn) (dRel_sq x d n hn) 4).mkQ a

theorem topEvaluation_ordinary_representative (a : Erel x d n hn 4)
    (ha : dRel x d n hn 4 a = 0) :
    topEvaluation x d n hn raw a =
      (P029Ordinary.relativeRepresentative x d n hn raw 4 a).hom
        (PD12.originalPhysicalCycle x d n hn) := by
  have h := ConcreteCategory.congr_hom
    (chainKronecker_π ((AD06.relativeOrdinary x d n hn).sc 4)
      (P029Ordinary.relativeRepresentative x d n hn raw 4 a)
      (ordinaryTopIntegration_cocycle x d n hn raw a ha))
    (PD12.originalPhysicalRationalCycle x d n hn)
  change (ordinaryTopEvaluationOnHomology x d n hn raw a ha).hom
    (((AD06.relativeOrdinary x d n hn).homologyπ 4).hom
      (PD12.originalPhysicalRationalCycle x d n hn)) =
    (P029Ordinary.relativeRepresentative x d n hn raw 4 a).hom
      (((AD06.relativeOrdinary x d n hn).iCycles 4).hom
        (PD12.originalPhysicalRationalCycle x d n hn)) at h
  have hp : ((AD06.relativeOrdinary x d n hn).homologyπ 4).hom
      (PD12.originalPhysicalRationalCycle x d n hn) = PD11.originalRelativeFundamentalClass x d n hn :=
    PD12.originalPhysicalRationalCycle_class x d n hn
  have hi : ((AD06.relativeOrdinary x d n hn).iCycles 4).hom
      (PD12.originalPhysicalRationalCycle x d n hn) = PD12.originalPhysicalCycle x d n hn :=
    PD12.originalPhysicalRationalCycle_i x d n hn
  rw [hp, hi] at h
  exact (topEvaluation_ordinary x d n hn raw a ha).trans h

theorem fundamental_ne_zero_of_topEvaluation_ne_zero (a : Erel x d n hn 4)
    (ha : dRel x d n hn 4 a = 0) (h : topEvaluation x d n hn raw a ≠ 0) :
    PD11.originalRelativeFundamentalClass x d n hn ≠ 0 := by
  intro hF
  apply h
  rw [topEvaluation_ordinary x d n hn raw a ha, hF, map_zero]

theorem topFormClass_eq_of_topEvaluation
    (hF : PD11.originalRelativeFundamentalClass x d n hn ≠ 0)
    (a b : Cycles (dRel x d n hn) 4)
    (hab : topEvaluation x d n hn raw a.val = topEvaluation x d n hn raw b.val) :
    topFormClass x d n hn a = topFormClass x d n hn b := by
  apply ((actualDR04Data x d n hn raw).DR_rel 4).injective
  have hA := (SC28.actualDR04_relative_forward x d n hn raw 4 (topFormClass x d n hn a)).trans
    (P029Ordinary.relativeH_mk x d n hn raw 4 a)
  have hB := (SC28.actualDR04_relative_forward x d n hn raw 4 (topFormClass x d n hn b)).trans
    (P029Ordinary.relativeH_mk x d n hn raw 4 b)
  refine hA.trans ((ordinaryTop_class_eq_of_evaluation x d n hn hF _ _
    (P029Ordinary.relativeRepresentative_closed x d n hn raw 4 a.val a.property)
    (P029Ordinary.relativeRepresentative_closed x d n hn raw 4 b.val b.property) ?_).trans hB.symm)
  exact (topEvaluation_ordinary_representative x d n hn raw a.val a.property).symm.trans
    (hab.trans (topEvaluation_ordinary_representative x d n hn raw b.val b.property))

/-- A concrete coefficient, not a choice of a basis or a new normalization. -/
theorem topFormClass_multiple (u a : Cycles (dRel x d n hn) 4)
    (hu : topEvaluation x d n hn raw u.val ≠ 0) :
    topFormClass x d n hn a =
      (topEvaluation x d n hn raw a.val / topEvaluation x d n hn raw u.val) •
        topFormClass x d n hn u := by
  let c := topEvaluation x d n hn raw a.val / topEvaluation x d n hn raw u.val
  have hF := fundamental_ne_zero_of_topEvaluation_ne_zero x d n hn raw u.val u.property hu
  have he : topEvaluation x d n hn raw a.val = topEvaluation x d n hn raw (c • u).val := by
    change topEvaluation x d n hn raw a.val = topEvaluation x d n hn raw (c • u.val)
    rw [map_smul]
    exact (div_mul_cancel₀ _ hu).symm
  have hc := topFormClass_eq_of_topEvaluation x d n hn raw hF a (c • u) he
  exact hc.trans (map_smul (Boundaries (dRel x d n hn) (dRel_sq x d n hn) 4).mkQ c u)

/-- Every actual closed relative top form is a scalar multiple of one
nonzero calibration form plus an actual relative differential. -/
theorem topForm_exact_remainder (u a : Cycles (dRel x d n hn) 4)
    (hu : topEvaluation x d n hn raw u.val ≠ 0) :
    ∃ H : Erel x d n hn 3,
      a.val - (topEvaluation x d n hn raw a.val / topEvaluation x d n hn raw u.val) • u.val =
        dRel x d n hn 3 H := by
  let c := topEvaluation x d n hn raw a.val / topEvaluation x d n hn raw u.val
  let B := Boundaries (dRel x d n hn) (dRel_sq x d n hn) 4
  have hclass := topFormClass_multiple x d n hn raw u a hu
  have hk : B.mkQ (a-c • u) = 0 := by
    rw [map_sub, map_smul]
    exact sub_eq_zero.mpr hclass
  have hm : a-c • u ∈ B := by
    rw [← Submodule.ker_mkQ B]
    exact hk
  change ∃ H, dToCycles (dRel x d n hn) (dRel_sq x d n hn) 3 H = a-c • u at hm
  obtain ⟨H,hH⟩ := hm
  exact ⟨H, (congrArg Subtype.val hH).symm⟩

/-- Once a concrete local calibration is proved, one exactness argument
propagates it to every closed top form. The supplied functional and its
primitive-vanishing proof remain explicit for the SC25 analytic assembler. -/
theorem topFunctional_eq_of_calibration
    (I : Erel x d n hn 4 →ₗ[ℂ] ℂ)
    (hIexact : ∀ H : Erel x d n hn 3, I (dRel x d n hn 3 H) = 0)
    (u : Cycles (dRel x d n hn) 4)
    (hu : topEvaluation x d n hn raw u.val ≠ 0)
    (hIu : I u.val = topEvaluation x d n hn raw u.val)
    (a : Cycles (dRel x d n hn) 4) :
    I a.val = topEvaluation x d n hn raw a.val := by
  obtain ⟨H, hH⟩ := topForm_exact_remainder x d n hn raw u a hu
  have h := congrArg I hH
  rw [map_sub, map_smul, hIexact H, hIu] at h
  exact (sub_eq_zero.mp h).trans (div_mul_cancel₀ _ hu)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
