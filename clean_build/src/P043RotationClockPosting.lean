import P037OpenPartialDiffeomorphs

/-! The literal P043 clock reflection.  This partial posting sends every
short-tail point `(y,u)` to `(y,2-u)` in the actual product cylinder.  Its
inverse is defined precisely on the open past ray `t < 2 + gamma`.
No nonlinear time parametrization occurs in this map. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 160000
open Set Function Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationClockPosting

def reflection (c : ℝ) : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞ where
  toEquiv := {
    toFun := fun t => c-t
    invFun := fun t => c-t
    left_inv := fun t => by ring
    right_inv := fun t => by ring }
  contMDiff_toFun := (contDiff_const.sub contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.sub contDiff_id).contMDiff

variable {Y E H : Type*} [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [ChartedSpace H Y] (I : ModelWithCorners ℝ E H)

def productReflection (c : ℝ) :
    Diffeomorph (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Y×ℝ) (Y×ℝ) ∞ :=
  (Diffeomorph.refl I Y ∞).prodCongr (reflection c)

theorem productReflection_value (c : ℝ) (p : Y×ℝ) :
    productReflection I c p=(p.1,c-p.2) := rfl

theorem productReflection_inverse (c : ℝ) (p : Y×ℝ) :
    (productReflection I c).symm p=(p.1,c-p.2) := rfl

def openTimePosting (c : ℝ) (U : TopologicalSpace.Opens ℝ) (hU : Nonempty U) :
    PartialDiffeomorph (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Y×U) (Y×ℝ) ∞ :=
  (P037OpenPartial.productOpenInclusion I U hU).trans
    (productReflection I c).toPartialDiffeomorph

theorem openTimePosting_value (c : ℝ) (U : TopologicalSpace.Opens ℝ)
    (hU : Nonempty U) (p : Y×U) :
    openTimePosting I c U hU p=(p.1,c-p.2.val) := rfl

theorem openTimePosting_source (c : ℝ) (U : TopologicalSpace.Opens ℝ)
    (hU : Nonempty U) :
    (openTimePosting (Y:=Y) I c U hU).source=univ := by
  ext p
  change (p∈(P037OpenPartial.productOpenInclusion I U hU).source ∧
    P037OpenPartial.productOpenInclusion I U hU p∈(univ : Set (Y×ℝ))) ↔ p∈univ
  rw [P037OpenPartial.productOpenInclusion_source]
  simp only [mem_univ,and_self]

theorem openTimePosting_target (c : ℝ) (U : TopologicalSpace.Opens ℝ)
    (hU : Nonempty U) :
    (openTimePosting (Y:=Y) I c U hU).target={p | c-p.2∈U} := by
  ext p
  change (p∈(univ : Set (Y×ℝ)) ∧
    (p.1,c-p.2)∈(P037OpenPartial.productOpenInclusion I U hU).target) ↔ c-p.2∈U
  rw [P037OpenPartial.productOpenInclusion_target]
  simp only [mem_univ,mem_prod,true_and]
  rfl

theorem openTimePosting_inverse_value (c : ℝ) (U : TopologicalSpace.Opens ℝ)
    (hU : Nonempty U) (p : Y×ℝ) (hp : c-p.2∈U) :
    (openTimePosting I c U hU).symm p=(p.1,⟨c-p.2,hp⟩) := by
  let q : Y×U := (p.1,⟨c-p.2,hp⟩)
  have hq : q∈(openTimePosting I c U hU).source := by
    rw [openTimePosting_source];trivial
  have he : openTimePosting I c U hU q=p := by
    rw [openTimePosting_value]
    apply Prod.ext
    · rfl
    · change c-(c-p.2)=p.2
      ring
  have hleft := (openTimePosting I c U hU).left_inv hq
  rw [he] at hleft
  exact hleft

theorem openTimePosting_boundary_action (c : ℝ) (U : TopologicalSpace.Opens ℝ)
    (hU : Nonempty U) (a : Y→Y) (p : Y×U) :
    openTimePosting I c U hU (a p.1,p.2)=
      (a (openTimePosting I c U hU p).1,(openTimePosting I c U hU p).2) := rfl

def shortTime (gamma : ℝ) : TopologicalSpace.Opens ℝ := ⟨Ioi (-gamma),isOpen_Ioi⟩

theorem shortTime_nonempty (gamma : ℝ) : Nonempty (shortTime gamma) :=
  ⟨⟨-gamma+1,by change -gamma < -gamma+1;linarith⟩⟩

def tailToCylinder (gamma : ℝ) :
    PartialDiffeomorph (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
      (Y×shortTime gamma) (Y×ℝ) ∞ :=
  openTimePosting I 2 (shortTime gamma) (shortTime_nonempty gamma)

theorem tailToCylinder_value (gamma : ℝ) (p : Y×shortTime gamma) :
    tailToCylinder I gamma p=(p.1,2-p.2.val) := rfl

theorem tailToCylinder_source (gamma : ℝ) :
    (tailToCylinder (Y:=Y) I gamma).source=univ :=
  openTimePosting_source I 2 (shortTime gamma) (shortTime_nonempty gamma)

theorem tailToCylinder_target (gamma : ℝ) :
    (tailToCylinder (Y:=Y) I gamma).target={p | p.2<2+gamma} := by
  rw [tailToCylinder,openTimePosting_target]
  ext p
  change -gamma<2-p.2 ↔ p.2<2+gamma
  constructor <;> intro h <;> linarith only [h]

theorem tailToCylinder_inverse_value (gamma : ℝ) (p : Y×ℝ) (hp : p.2<2+gamma) :
    (tailToCylinder I gamma).symm p=
      (p.1,⟨2-p.2,by change -gamma<2-p.2;linarith only [hp]⟩) :=
  openTimePosting_inverse_value I 2 (shortTime gamma) (shortTime_nonempty gamma) p
    (by change -gamma<2-p.2;linarith only [hp])

#print axioms tailToCylinder
#print axioms tailToCylinder_inverse_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationClockPosting
