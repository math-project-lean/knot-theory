import P029SC28AbsoluteLocalNaturality
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ChartPositivePairMapTransfer

/-! Positive coordinate degree at a fixed point determines the actual
integral point-pair action. All maps are the original native relative maps. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
open CategoryTheory Set Function DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.LocalDegree
open PD05
variable {X E : Type} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem integral_fixed_of_positive_chart
    (h : X ≃ₜ X) (p : X) (hp : h p = p)
    (e : OpenPartialHomeomorph X E) (he : p ∈ e.source)
    (hd : DifferentiableAt ℝ (actualRelativeChartOverlap e (h.toOpenPartialHomeomorph.trans e)) (e p))
    (pos : 0 < LinearMap.det
      (fderiv ℝ (actualRelativeChartOverlap e (h.toOpenPartialHomeomorph.trans e)) (e p)).toLinearMap)
    (j : ℕ) (rank : Module.finrank ℝ E = j+1) :
    ∀ z : integralLocalHomology (j+1) p, localIntegralEnd h p hp (j+1) z = z := by
  intro z
  have hhe : h p ∈ e.source := hp.symm ▸ he
  have mf : MapsTo (homeoMap h) ({p}ᶜ) ({h p}ᶜ) :=
    fun q hq heq => hq (h.injective heq)
  have same := physicalChartToZero_positive_overlap e
    (h.toOpenPartialHomeomorph.trans e) p he ⟨trivial,hhe⟩ hd pos j rank
  have nat := PD06.ct08_normalized_core_chart_naturality (j+1)
    (homeoMap h) p h.toOpenPartialHomeomorph e.source e.open_source he
    (fun _ _ => trivial) (fun _ _ => rfl) mf e hhe z
  have nat' : physicalChartToZero (j+1) (h.toOpenPartialHomeomorph.trans e)
      p ⟨trivial,hhe⟩ z =
      physicalChartToZero (j+1) e p he (localIntegralEnd h p hp (j+1) z) := by
    have hp' : (homeoMap h) p = p := hp
    let w := integralRelativeHomologyMap (j+1) (homeoMap h) mf z
    have pointRead {q : X} (s : (homeoMap h) p = q) (hq : q ∈ e.source) :
        physicalChartToZero (j+1) e ((homeoMap h) p) (s.symm ▸ hq) w =
          physicalChartToZero (j+1) e q hq ((castLocal (j+1) s) w) := by
      subst q
      rfl
    have cast : (castLocal (j+1) hp') w = localIntegralEnd h p hp (j+1) z :=
      local_targetPoint_cast (j+1) ({p}ᶜ : Set X) (homeoMap h) hp'
        mf (fixedComplement h p hp) z
    exact nat.trans ((pointRead hp' he).trans
      (congrArg (physicalChartToZero (j+1) e p he) cast))
  have equal : physicalChartToZero (j+1) e p he z =
      physicalChartToZero (j+1) e p he (localIntegralEnd h p hp (j+1) z) :=
    (LinearMap.congr_fun same z).trans nat'
  apply (actualPhysicalChartNormalizingIso (j+1) e p he).toLinearEquiv.injective
  exact equal.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.LocalDegree
