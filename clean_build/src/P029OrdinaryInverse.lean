import P029GlobalComparison
import P029OrdinaryRepresentativeChain
import P029CochainClassDifference

universe uRaw36

/-! Actual ordinary inverse representatives and primitives for the unchanged
original DR04 complexes. Every selection below is made from the proved global
finite-Cech comparison followed by the fixed original AD06 inverse. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
open CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordinary
open SC01 SC20Actual P022Homological P029FiniteFiltration
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀ q, AddCommGroup (OmegaF x d n hn q) := filledGroups x d n hn
local instance : ∀ q, Module ℂ (OmegaF x d n hn q) := filledMods x d n hn
local instance : ∀ q, AddCommGroup (Erel x d n hn q) := relativeGroups x d n hn
local instance : ∀ q, Module ℂ (Erel x d n hn q) := relativeMods x d n hn

/-- Full original absolute DR04 representative comparison with ordinary cochains.
This composes two proved comparisons and adds no global isomorphism hypothesis. -/
theorem absolute_comparison : ComparisonWitness
    (fun q => OmegaF x d n hn q)
    (fun q => (AD06.absoluteOrdinary x d n hn).X q ⟶ complexCoeff)
    (fun q => (dFilled x d n hn q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (AD06.absoluteOrdinary x d n hn) q).toAddMonoidHom)
    (fun q => (absoluteRepresentativeLinear x d n hn raw q).toAddMonoidHom) :=
  comparison_comp
    (fun q => OmegaF x d n hn q)
    (fun q => (AD06.absoluteAdmissible x d n hn).X q ⟶ complexCoeff)
    (fun q => (AD06.absoluteOrdinary x d n hn).X q ⟶ complexCoeff)
    (fun q => (dFilled x d n hn q).toAddMonoidHom)
    (fun q => (P029Global.absoluteDifferential x d n hn q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (AD06.absoluteOrdinary x d n hn) q).toAddMonoidHom)
    (fun q => (P029Global.absoluteIntegralLinear x d n hn q).toAddMonoidHom)
    (fun q => (absoluteInverseCochain x d n hn raw q).toAddMonoidHom)
    (fun q a => LinearMap.congr_fun (P029Global.absolute_chain x d n hn q) a)
    (absoluteInverseCochain_chain x d n hn raw)
    (P029Global.absolute_comparison x d n hn raw)
    (absoluteInverseCochain_comparison x d n hn raw)

/-- The chosen genuine closed original degree-zero form lifting an actual
ordinary cocycle. Its representative equality is exact in degree zero. -/
def absoluteInverseZero
    (c : (AD06.absoluteOrdinary x d n hn).X 0 ⟶ complexCoeff)
    (hc : (AD06.absoluteOrdinary x d n hn).d 1 0 ≫ c = 0) :
    Cycles (dFilled x d n hn) 0 :=
  ⟨Classical.choose ((absolute_comparison x d n hn raw).lift_zero c hc),
    (Classical.choose_spec ((absolute_comparison x d n hn raw).lift_zero c hc)).1⟩

theorem absolute_inverse_zero
    (c : (AD06.absoluteOrdinary x d n hn).X 0 ⟶ complexCoeff)
    (hc : (AD06.absoluteOrdinary x d n hn).d 1 0 ≫ c = 0) :
    absoluteRepresentative x d n hn raw 0 (absoluteInverseZero x d n hn raw c hc).val = c :=
  (Classical.choose_spec ((absolute_comparison x d n hn raw).lift_zero c hc)).2

/-- The chosen closed original form representing the inverse of an actual
ordinary cocycle in positive degree. -/
def absoluteInverseSucc (q : ℕ)
    (c : (AD06.absoluteOrdinary x d n hn).X (q+1) ⟶ complexCoeff)
    (hc : (AD06.absoluteOrdinary x d n hn).d ((q+1)+1) (q+1) ≫ c = 0) :
    Cycles (dFilled x d n hn) (q+1) :=
  ⟨Classical.choose ((absolute_comparison x d n hn raw).lift_succ q c hc),
    (Classical.choose_spec (Classical.choose_spec
      ((absolute_comparison x d n hn raw).lift_succ q c hc))).1⟩

/-- The actual ordinary coboundary correction for the selected inverse form. -/
def absoluteInverseCorrection (q : ℕ)
    (c : (AD06.absoluteOrdinary x d n hn).X (q+1) ⟶ complexCoeff)
    (hc : (AD06.absoluteOrdinary x d n hn).d ((q+1)+1) (q+1) ≫ c = 0) :
    (AD06.absoluteOrdinary x d n hn).X q ⟶ complexCoeff :=
  Classical.choose (Classical.choose_spec
    ((absolute_comparison x d n hn raw).lift_succ q c hc))

theorem absolute_inverse_correction (q : ℕ)
    (c : (AD06.absoluteOrdinary x d n hn).X (q+1) ⟶ complexCoeff)
    (hc : (AD06.absoluteOrdinary x d n hn).d ((q+1)+1) (q+1) ≫ c = 0) :
    c - absoluteRepresentative x d n hn raw (q+1)
        (absoluteInverseSucc x d n hn raw q c hc).val =
      (AD06.absoluteOrdinary x d n hn).d (q+1) q ≫
        absoluteInverseCorrection x d n hn raw q c hc :=
  (Classical.choose_spec (Classical.choose_spec
    ((absolute_comparison x d n hn raw).lift_succ q c hc))).2

/-- Uniform selected inverse representative, still valued in the exact
original closed-form space rather than an alternative cochain model. -/
def absoluteInverseRepresentative (q : ℕ)
    (c : (AD06.absoluteOrdinary x d n hn).X q ⟶ complexCoeff)
    (hc : (AD06.absoluteOrdinary x d n hn).d (q+1) q ≫ c = 0) :
    Cycles (dFilled x d n hn) q := by
  cases q with
  | zero => exact absoluteInverseZero x d n hn raw c hc
  | succ q => exact absoluteInverseSucc x d n hn raw q c hc

theorem absolute_inverse_image_zero
    (c : (AD06.absoluteOrdinary x d n hn).X 0 ⟶ complexCoeff)
    (hc : (AD06.absoluteOrdinary x d n hn).d 1 0 ≫ c = 0) :
    absoluteH x d n hn raw 0
      ((Boundaries (dFilled x d n hn) (dFilled_sq x d n hn) 0).mkQ
        (absoluteInverseZero x d n hn raw c hc)) =
      cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.absoluteOrdinary x d n hn))
        0 c hc := by
  rw [absoluteH_mk]
  congr 1
  exact absolute_inverse_zero x d n hn raw c hc

theorem absolute_inverse_image_succ (q : ℕ)
    (c : (AD06.absoluteOrdinary x d n hn).X (q+1) ⟶ complexCoeff)
    (hc : (AD06.absoluteOrdinary x d n hn).d ((q+1)+1) (q+1) ≫ c = 0) :
    absoluteH x d n hn raw (q+1)
      ((Boundaries (dFilled x d n hn) (dFilled_sq x d n hn) (q+1)).mkQ
        (absoluteInverseSucc x d n hn raw q c hc)) =
      cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.absoluteOrdinary x d n hn))
        (q+1) c hc := by
  rw [absoluteH_mk]
  exact (cochainClass_eq_of_difference
    (coefficientDualComplex ℂ complexCoeff (AD06.absoluteOrdinary x d n hn)) q c
    (absoluteRepresentative x d n hn raw (q+1)
      (absoluteInverseSucc x d n hn raw q c hc).val) hc
    (absoluteRepresentative_closed x d n hn raw (q+1)
      (absoluteInverseSucc x d n hn raw q c hc).val
      (absoluteInverseSucc x d n hn raw q c hc).property)
    (absoluteInverseCorrection x d n hn raw q c hc)
    (absolute_inverse_correction x d n hn raw q c hc)).symm

/-- The selected closed form maps to the given actual ordinary cohomology class. -/
theorem absolute_inverse_image (q : ℕ)
    (c : (AD06.absoluteOrdinary x d n hn).X q ⟶ complexCoeff)
    (hc : (AD06.absoluteOrdinary x d n hn).d (q+1) q ≫ c = 0) :
    absoluteH x d n hn raw q
      ((Boundaries (dFilled x d n hn) (dFilled_sq x d n hn) q).mkQ
        (absoluteInverseRepresentative x d n hn raw q c hc)) =
      cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.absoluteOrdinary x d n hn))
        q c hc := by
  cases q with
  | zero => exact absolute_inverse_image_zero x d n hn raw c hc
  | succ q => exact absolute_inverse_image_succ x d n hn raw q c hc

/-- A closed original form whose actual ordinary representative vanishes in
degree zero is itself zero. -/
theorem absolute_kernel_zero (a : OmegaF x d n hn 0)
    (ha : dFilled x d n hn 0 a = 0)
    (h : absoluteRepresentative x d n hn raw 0 a = 0) : a = 0 :=
  (absolute_comparison x d n hn raw).kernel_zero a ha h

/-- The selected primitive remains an actual original form. For the relative
case its type is the unchanged tangential-trace kernel. -/
def absoluteKernelPrimitive (q : ℕ) (a : OmegaF x d n hn (q+1))
    (c : (AD06.absoluteOrdinary x d n hn).X q ⟶ complexCoeff)
    (ha : dFilled x d n hn (q+1) a = 0)
    (h : absoluteRepresentative x d n hn raw (q+1) a =
      (AD06.absoluteOrdinary x d n hn).d (q+1) q ≫ c) : OmegaF x d n hn q :=
  Classical.choose ((absolute_comparison x d n hn raw).kernel_succ q a c ha h)

theorem absolute_kernel_primitive (q : ℕ) (a : OmegaF x d n hn (q+1))
    (c : (AD06.absoluteOrdinary x d n hn).X q ⟶ complexCoeff)
    (ha : dFilled x d n hn (q+1) a = 0)
    (h : absoluteRepresentative x d n hn raw (q+1) a =
      (AD06.absoluteOrdinary x d n hn).d (q+1) q ≫ c) :
    dFilled x d n hn q (absoluteKernelPrimitive x d n hn raw q a c ha h) = a :=
  Classical.choose_spec ((absolute_comparison x d n hn raw).kernel_succ q a c ha h)

/-- Full original relative DR04 representative comparison with ordinary cochains.
This composes two proved comparisons and adds no global isomorphism hypothesis. -/
theorem relative_comparison : ComparisonWitness
    (fun q => Erel x d n hn q)
    (fun q => (AD06.relativeOrdinary x d n hn).X q ⟶ complexCoeff)
    (fun q => (dRel x d n hn q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (AD06.relativeOrdinary x d n hn) q).toAddMonoidHom)
    (fun q => (relativeRepresentativeLinear x d n hn raw q).toAddMonoidHom) :=
  comparison_comp
    (fun q => Erel x d n hn q)
    (fun q => (AD06.relativeAdmissible x d n hn).X q ⟶ complexCoeff)
    (fun q => (AD06.relativeOrdinary x d n hn).X q ⟶ complexCoeff)
    (fun q => (dRel x d n hn q).toAddMonoidHom)
    (fun q => (P029Global.relativeDifferential x d n hn q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (AD06.relativeOrdinary x d n hn) q).toAddMonoidHom)
    (fun q => (P029Global.relativeIntegralLinear x d n hn q).toAddMonoidHom)
    (fun q => (relativeInverseCochain x d n hn raw q).toAddMonoidHom)
    (fun q a => LinearMap.congr_fun (P029Global.relative_chain x d n hn q) a)
    (relativeInverseCochain_chain x d n hn raw)
    (P029Global.relative_comparison x d n hn raw)
    (relativeInverseCochain_comparison x d n hn raw)

/-- The chosen genuine closed original degree-zero form lifting an actual
ordinary cocycle. Its representative equality is exact in degree zero. -/
def relativeInverseZero
    (c : (AD06.relativeOrdinary x d n hn).X 0 ⟶ complexCoeff)
    (hc : (AD06.relativeOrdinary x d n hn).d 1 0 ≫ c = 0) :
    Cycles (dRel x d n hn) 0 :=
  ⟨Classical.choose ((relative_comparison x d n hn raw).lift_zero c hc),
    (Classical.choose_spec ((relative_comparison x d n hn raw).lift_zero c hc)).1⟩

theorem relative_inverse_zero
    (c : (AD06.relativeOrdinary x d n hn).X 0 ⟶ complexCoeff)
    (hc : (AD06.relativeOrdinary x d n hn).d 1 0 ≫ c = 0) :
    relativeRepresentative x d n hn raw 0 (relativeInverseZero x d n hn raw c hc).val = c :=
  (Classical.choose_spec ((relative_comparison x d n hn raw).lift_zero c hc)).2

/-- The chosen closed original form representing the inverse of an actual
ordinary cocycle in positive degree. -/
def relativeInverseSucc (q : ℕ)
    (c : (AD06.relativeOrdinary x d n hn).X (q+1) ⟶ complexCoeff)
    (hc : (AD06.relativeOrdinary x d n hn).d ((q+1)+1) (q+1) ≫ c = 0) :
    Cycles (dRel x d n hn) (q+1) :=
  ⟨Classical.choose ((relative_comparison x d n hn raw).lift_succ q c hc),
    (Classical.choose_spec (Classical.choose_spec
      ((relative_comparison x d n hn raw).lift_succ q c hc))).1⟩

/-- The actual ordinary coboundary correction for the selected inverse form. -/
def relativeInverseCorrection (q : ℕ)
    (c : (AD06.relativeOrdinary x d n hn).X (q+1) ⟶ complexCoeff)
    (hc : (AD06.relativeOrdinary x d n hn).d ((q+1)+1) (q+1) ≫ c = 0) :
    (AD06.relativeOrdinary x d n hn).X q ⟶ complexCoeff :=
  Classical.choose (Classical.choose_spec
    ((relative_comparison x d n hn raw).lift_succ q c hc))

theorem relative_inverse_correction (q : ℕ)
    (c : (AD06.relativeOrdinary x d n hn).X (q+1) ⟶ complexCoeff)
    (hc : (AD06.relativeOrdinary x d n hn).d ((q+1)+1) (q+1) ≫ c = 0) :
    c - relativeRepresentative x d n hn raw (q+1)
        (relativeInverseSucc x d n hn raw q c hc).val =
      (AD06.relativeOrdinary x d n hn).d (q+1) q ≫
        relativeInverseCorrection x d n hn raw q c hc :=
  (Classical.choose_spec (Classical.choose_spec
    ((relative_comparison x d n hn raw).lift_succ q c hc))).2

/-- Uniform selected inverse representative, still valued in the exact
original closed-form space rather than an alternative cochain model. -/
def relativeInverseRepresentative (q : ℕ)
    (c : (AD06.relativeOrdinary x d n hn).X q ⟶ complexCoeff)
    (hc : (AD06.relativeOrdinary x d n hn).d (q+1) q ≫ c = 0) :
    Cycles (dRel x d n hn) q := by
  cases q with
  | zero => exact relativeInverseZero x d n hn raw c hc
  | succ q => exact relativeInverseSucc x d n hn raw q c hc

theorem relative_inverse_image_zero
    (c : (AD06.relativeOrdinary x d n hn).X 0 ⟶ complexCoeff)
    (hc : (AD06.relativeOrdinary x d n hn).d 1 0 ≫ c = 0) :
    relativeH x d n hn raw 0
      ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) 0).mkQ
        (relativeInverseZero x d n hn raw c hc)) =
      cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn))
        0 c hc := by
  rw [relativeH_mk]
  congr 1
  exact relative_inverse_zero x d n hn raw c hc

theorem relative_inverse_image_succ (q : ℕ)
    (c : (AD06.relativeOrdinary x d n hn).X (q+1) ⟶ complexCoeff)
    (hc : (AD06.relativeOrdinary x d n hn).d ((q+1)+1) (q+1) ≫ c = 0) :
    relativeH x d n hn raw (q+1)
      ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) (q+1)).mkQ
        (relativeInverseSucc x d n hn raw q c hc)) =
      cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn))
        (q+1) c hc := by
  rw [relativeH_mk]
  exact (cochainClass_eq_of_difference
    (coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn)) q c
    (relativeRepresentative x d n hn raw (q+1)
      (relativeInverseSucc x d n hn raw q c hc).val) hc
    (relativeRepresentative_closed x d n hn raw (q+1)
      (relativeInverseSucc x d n hn raw q c hc).val
      (relativeInverseSucc x d n hn raw q c hc).property)
    (relativeInverseCorrection x d n hn raw q c hc)
    (relative_inverse_correction x d n hn raw q c hc)).symm

/-- The selected closed form maps to the given actual ordinary cohomology class. -/
theorem relative_inverse_image (q : ℕ)
    (c : (AD06.relativeOrdinary x d n hn).X q ⟶ complexCoeff)
    (hc : (AD06.relativeOrdinary x d n hn).d (q+1) q ≫ c = 0) :
    relativeH x d n hn raw q
      ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) q).mkQ
        (relativeInverseRepresentative x d n hn raw q c hc)) =
      cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn))
        q c hc := by
  cases q with
  | zero => exact relative_inverse_image_zero x d n hn raw c hc
  | succ q => exact relative_inverse_image_succ x d n hn raw q c hc

/-- A closed original form whose actual ordinary representative vanishes in
degree zero is itself zero. -/
theorem relative_kernel_zero (a : Erel x d n hn 0)
    (ha : dRel x d n hn 0 a = 0)
    (h : relativeRepresentative x d n hn raw 0 a = 0) : a = 0 :=
  (relative_comparison x d n hn raw).kernel_zero a ha h

/-- The selected primitive remains an actual original form. For the relative
case its type is the unchanged tangential-trace kernel. -/
def relativeKernelPrimitive (q : ℕ) (a : Erel x d n hn (q+1))
    (c : (AD06.relativeOrdinary x d n hn).X q ⟶ complexCoeff)
    (ha : dRel x d n hn (q+1) a = 0)
    (h : relativeRepresentative x d n hn raw (q+1) a =
      (AD06.relativeOrdinary x d n hn).d (q+1) q ≫ c) : Erel x d n hn q :=
  Classical.choose ((relative_comparison x d n hn raw).kernel_succ q a c ha h)

theorem relative_kernel_primitive (q : ℕ) (a : Erel x d n hn (q+1))
    (c : (AD06.relativeOrdinary x d n hn).X q ⟶ complexCoeff)
    (ha : dRel x d n hn (q+1) a = 0)
    (h : relativeRepresentative x d n hn raw (q+1) a =
      (AD06.relativeOrdinary x d n hn).d (q+1) q ≫ c) :
    dRel x d n hn q (relativeKernelPrimitive x d n hn raw q a c ha h) = a :=
  Classical.choose_spec ((relative_comparison x d n hn raw).kernel_succ q a c ha h)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordinary
