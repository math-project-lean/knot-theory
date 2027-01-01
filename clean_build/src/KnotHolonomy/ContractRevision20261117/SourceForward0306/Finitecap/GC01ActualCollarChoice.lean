import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBiSmoothCollar
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/- Internal GC01 witness carrier for ONE constructed original collar. This
retains both smoothness directions and all original-time/ODE readbacks so
later atlas pieces cannot silently choose incompatible collars. It is not
an additional SOURCE input and carries no separate completion credit. -/
section
variable (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
def ActualCollarLaws (ε : ℝ) (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
    (H : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ≃ₜ
        ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val))) : Prop :=
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    (∀ z, (H z).val = γ z.val) ∧
    IsOpen (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)) ∧
    ContMDiffOn (I.prod (modelWithCornersSelf ℝ ℝ)) I ∞ γ
      (actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ∧
    ContMDiffOn I (I.prod (modelWithCornersSelf ℝ ℝ)) ∞
      (collarInverseMap (actualBoundary x d n hn) ε γ H)
      (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)) ∧
    (∀ b ∈ actualBoundary x d n hn, γ (b,0) = b) ∧
    (∀ z, actualBoundaryDefiningCandidate x d n hn (H z).val = z.val.2) ∧
    (∀ b ∈ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 ε,
      HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I (fun s => γ (b,s))
        (Set.Ico 0 ε) t (ContinuousLinearMap.toSpanSingleton ℝ
          (actualNormalizedInwardVector x d n hn (γ (b,t)))))

/-- A dependent tuple avoids generating recursive eliminators for the large analytic fields. -/
def ActualNativeCollarData :=
  Σ t : ℝ, Σ g : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
    { H : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 t) ≃ₜ
        ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 t) => g z.val)) //
      0 < t ∧ ActualCollarLaws x d n hn t g H }

namespace ActualNativeCollarData
variable {x d n hn} (D : ActualNativeCollarData x d n hn)
def time : ℝ := D.1
theorem time_pos : 0 < D.time := D.2.2.property.1
def flow : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n := D.2.1
def homeomorph : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 D.time) ≃ₜ
    ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 D.time) => D.flow z.val)) := D.2.2.val
theorem laws : ActualCollarLaws x d n hn D.time D.flow D.homeomorph := D.2.2.property.2

theorem readback :  ∀ z, (D.homeomorph z).val = D.flow z.val :=
  D.laws.1

theorem image_open :  IsOpen (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 D.time) => D.flow z.val)) :=
  D.laws.2.1

theorem forward_smooth : 
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ContMDiffOn (I.prod (modelWithCornersSelf ℝ ℝ)) I ∞ D.flow
      (actualBoundary x d n hn ×ˢ Set.Ico 0 D.time) :=
  D.laws.2.2.1

theorem inverse_smooth : 
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ContMDiffOn I (I.prod (modelWithCornersSelf ℝ ℝ)) ∞
      (collarInverseMap (actualBoundary x d n hn) D.time D.flow D.homeomorph)
      (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 D.time) => D.flow z.val)) :=
  D.laws.2.2.2.1

theorem initial :  ∀ b ∈ actualBoundary x d n hn, D.flow (b,0) = b :=
  D.laws.2.2.2.2.1

theorem clock :  ∀ z, actualBoundaryDefiningCandidate x d n hn (D.homeomorph z).val = z.val.2
    := D.laws.2.2.2.2.2.1

theorem native_ODE :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ b ∈ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 D.time,
      HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I (fun s => D.flow (b,s))
        (Set.Ico 0 D.time) t (ContinuousLinearMap.toSpanSingleton ℝ
          (actualNormalizedInwardVector x d n hn (D.flow (b,t)))) :=
  D.laws.2.2.2.2.2.2

end ActualNativeCollarData

end

#check ActualNativeCollarData

/-- A fixed collar is PRODUCED by the proved original-F collar theorem;
none of the witness fields are caller assumptions. -/
def actualNativeCollarData (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    ActualNativeCollarData x d n hn := Classical.choice (by
  obtain ⟨ε,hε,γ,H,h⟩ :=
    actualBoundary_bismooth_collar x d n hn
  exact ⟨⟨ε,γ,H,hε,h⟩⟩)

#print axioms actualNativeCollarData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
