import KnotHolonomy.ContractRevision20261109.SourceCapCircularParameters

/-! Literal two-half path decomposition and endpoint readback for an
actual continuous covering lift. The later receiver supplies the actual
semicircle paths and lifts; no cap monodromy is postulated here. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourcePathHalfMonodromy
open SourceCapCircularParameters

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

def pathFirstHalf {a b : X} (γ : Path a b) : Path a (γ halfPoint) where
  toFun s:=γ (outerHalfTime s)
  continuous_toFun:=γ.continuous.comp outerHalfTime.continuous
  source':=by rw [outerHalfTime_zero,γ.source]
  target':=by rw [outerHalfTime_one]

def pathSecondHalf {a b : X} (γ : Path a b) : Path (γ halfPoint) b where
  toFun s:=γ (innerHalfTime s)
  continuous_toFun:=γ.continuous.comp innerHalfTime.continuous
  source':=by rw [innerHalfTime_zero]
  target':=by rw [innerHalfTime_one,γ.target]

theorem path_halves_trans {a b : X} (γ : Path a b) :
    (pathFirstHalf γ).trans (pathSecondHalf γ)=γ := by
  apply Path.ext
  funext s
  rw [Path.trans_apply]
  split_ifs with hs
  · change γ (outerHalfTime _)=γ s
    congr 1
    apply Subtype.ext
    change (2*(s:ℝ))/2=(s:ℝ)
    ring
  · change γ (innerHalfTime _)=γ s
    congr 1
    apply Subtype.ext
    change (1+(2*(s:ℝ)-1))/2=(s:ℝ)
    ring

variable {p : E→X} (hp : IsCoveringMap p)

theorem monodromy_path_halves {a b : X} (γ : Path a b) (e : p⁻¹'{a}) :
    hp.monodromy (Path.Homotopic.Quotient.mk (pathSecondHalf γ))
      (hp.monodromy (Path.Homotopic.Quotient.mk (pathFirstHalf γ)) e)=
    hp.monodromy (Path.Homotopic.Quotient.mk γ) e := by
  rw [←hp.monodromy_trans_apply,←Path.Homotopic.Quotient.mk_trans,path_halves_trans]

theorem monodromy_injective {a b : X} (γ : Path.Homotopic.Quotient a b) :
    Injective (hp.monodromy γ) := by
  intro e f h
  have hh:=congrArg (hp.monodromy γ.symm) h
  rw [←hp.monodromy_trans_apply,←hp.monodromy_trans_apply,
    Path.Homotopic.Quotient.trans_symm,hp.monodromy_refl] at hh
  exact hh

theorem monodromy_eq_of_continuous_lift {a b : X} (γ : Path a b)
    (F : C(I,E)) (hF : ∀ t, p (F t)=γ t)
    (ea : p⁻¹'{a}) (eb : p⁻¹'{b}) (h0 : F 0=ea.val) (h1 : F 1=eb.val) :
    hp.monodromy (Path.Homotopic.Quotient.mk γ) ea=eb := by
  let Γ : Path ea.val eb.val :=
    { toFun:=F, continuous_toFun:=F.continuous, source':=h0, target':=h1 }
  apply hp.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ)
  change Path.Homotopic.Quotient.mk (Γ.map hp.continuous)=
    (Path.Homotopic.Quotient.mk γ).cast _ _
  rw [←Path.Homotopic.Quotient.mk_cast]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  exact hF t

#print axioms path_halves_trans
#print axioms monodromy_eq_of_continuous_lift
end KnotHolonomy.ContractRevision20261109.SourcePathHalfMonodromy
