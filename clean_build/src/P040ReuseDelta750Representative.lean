import P040ReuseDelta750Cycles
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Delta750
open Gauss730Coefficient Relative746
theorem restrictedSequence (S : ShortComplex (ChainComplex (ModuleCat ℚ) ℕ)) (hS : S.ShortExact) :
    (S.map restrictChains).ShortExact := by
  let := hS.mono_f
  let := hS.epi_g
  exact hS.map restrictChains

/-- The two ORIGINAL connecting maps agree under canonical homology comparison
on every actual lifted cycle. These are chain lifting equations, not an assumed
connecting-map equality or orientation premise. -/
theorem restricted_delta_on_lift
    (S : ShortComplex (ChainComplex (ModuleCat ℚ) ℕ)) (hS : S.ShortExact)
    (z₃ : S.X₃.cycles 2) (x₂ : S.X₂.X 2)
    (hx : S.g.f 2 x₂ = S.X₃.iCycles 2 z₃)
    (z₁ : S.X₁.cycles 1)
    (hd : S.f.f 1 (S.X₁.iCycles 1 z₁) = S.X₂.d 2 1 x₂) :
    (homologyComparison S.X₁ 1).hom
      ((restrictedSequence S hS).δ 2 1 rfl
        ((restrictChains.obj S.X₃).homologyπ 2 ((cycleComparison S.X₃ 2).inv z₃))) =
      hS.δ 2 1 rfl (S.X₃.homologyπ 2 z₃) := by
  have hi₃ := congrArg (fun f => f z₃) (inverseCycle_i S.X₃ 2)
  have hi₁ := congrArg (fun f => f z₁) (inverseCycle_i S.X₁ 1)
  have hp₁ := congrArg (fun f => f z₁) (inverseCycle_homology S.X₁ 1)
  have hx' : ((S.map restrictChains).g.f 2) x₂ =
      (restrictChains.obj S.X₃).iCycles 2 ((cycleComparison S.X₃ 2).inv z₃) := by
    change S.g.f 2 x₂ = _
    exact hx.trans hi₃.symm
  have hd' : ((S.map restrictChains).f.f 1)
      ((restrictChains.obj S.X₁).iCycles 1 ((cycleComparison S.X₁ 1).inv z₁)) =
      (restrictChains.obj S.X₂).d 2 1 x₂ := by
    change S.f.f 1 _ = S.X₂.d 2 1 x₂
    exact (congrArg (fun z => S.f.f 1 z) hi₁).trans hd
  have hR := (restrictedSequence S hS).moduleCat_δ_homologyπ 2 1 rfl
    ((cycleComparison S.X₃ 2).inv z₃) x₂ hx' ((cycleComparison S.X₁ 1).inv z₁) hd'
  have hQ := hS.moduleCat_δ_homologyπ 2 1 rfl z₃ x₂ hx z₁ hd
  exact (congrArg (fun a => (homologyComparison S.X₁ 1).hom a) hR).trans
    (hp₁.trans hQ.symm)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Delta750
