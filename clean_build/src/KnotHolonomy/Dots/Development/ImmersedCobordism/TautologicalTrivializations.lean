import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalTotalTopology

/-! # Genuine two-chart trivializations on the inherited tautological total space -/
noncomputable section
open Set Function Topology Bundle
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def northLocalBlowupTrivialization : Bundle.Trivialization ℂ localBlowupSphere where
  toFun x := (localBlowupSphere x, (localBlowdown x).1)
  invFun v := northBlowupFrom (northSlope v.1, v.2)
  source := {x | blowupHeight (localBlowupSphere x) ≠ -1}
  target := {s : BlowupSphere | blowupHeight s ≠ -1} ×ˢ univ
  map_source' _ hx := ⟨hx, mem_univ _⟩
  map_target' v _ := northSphere_height_ne_neg_one (northSlope v.1)
  left_inv' x hx := northBlowupFrom_to x hx
  right_inv' v hv := Prod.ext (northSphere_northSlope v.1 hv.1) rfl
  open_source := isOpen_ne.preimage (blowupHeight_continuous.comp localBlowupSphere_continuous)
  open_target := (isOpen_ne.preimage blowupHeight_continuous).prod isOpen_univ
  continuousOn_toFun :=
    (localBlowupSphere_continuous.prodMk (continuous_fst.comp localBlowdown_continuous)).continuousOn
  continuousOn_invFun := northBlowupFrom_continuous.comp_continuousOn
    ((northSlope_continuousOn.comp continuous_fst.continuousOn (fun _ hx => hx.1)).prodMk continuous_snd.continuousOn)
  baseSet := {s | blowupHeight s ≠ -1}
  open_baseSet := isOpen_ne.preimage blowupHeight_continuous
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

def tautologicalNorthTrivialization :
    Bundle.Trivialization ℂ (Bundle.TotalSpace.proj : TautologicalTotal → BlowupSphere) :=
  northLocalBlowupTrivialization.compHomeomorph tautologicalTotalHomeomorph

instance tautologicalNorthTrivialization_isLinear : tautologicalNorthTrivialization.IsLinear ℂ where
  linear s _ := ((LinearMap.fst ℂ ℂ ℂ).comp (tautologicalFiber s).subtype).isLinear

@[simp] theorem tautologicalNorthTrivialization_apply (x : TautologicalTotal) :
    tautologicalNorthTrivialization x = (x.proj, x.snd.val.1) := rfl

def southLocalBlowupTrivialization : Bundle.Trivialization ℂ localBlowupSphere where
  toFun x := (localBlowupSphere x, (localBlowdown x).2)
  invFun v := southBlowupFrom (southSlope v.1, v.2)
  source := {x | blowupHeight (localBlowupSphere x) ≠ 1}
  target := {s : BlowupSphere | blowupHeight s ≠ 1} ×ˢ univ
  map_source' _ hx := ⟨hx, mem_univ _⟩
  map_target' v _ := southSphere_height_ne_one (southSlope v.1)
  left_inv' x hx := southBlowupFrom_to x hx
  right_inv' v hv := Prod.ext (southSphere_southSlope v.1 hv.1) rfl
  open_source := isOpen_ne.preimage (blowupHeight_continuous.comp localBlowupSphere_continuous)
  open_target := (isOpen_ne.preimage blowupHeight_continuous).prod isOpen_univ
  continuousOn_toFun :=
    (localBlowupSphere_continuous.prodMk (continuous_snd.comp localBlowdown_continuous)).continuousOn
  continuousOn_invFun := southBlowupFrom_continuous.comp_continuousOn
    ((southSlope_continuousOn.comp continuous_fst.continuousOn (fun _ hx => hx.1)).prodMk continuous_snd.continuousOn)
  baseSet := {s | blowupHeight s ≠ 1}
  open_baseSet := isOpen_ne.preimage blowupHeight_continuous
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

def tautologicalSouthTrivialization :
    Bundle.Trivialization ℂ (Bundle.TotalSpace.proj : TautologicalTotal → BlowupSphere) :=
  southLocalBlowupTrivialization.compHomeomorph tautologicalTotalHomeomorph

instance tautologicalSouthTrivialization_isLinear : tautologicalSouthTrivialization.IsLinear ℂ where
  linear s _ := ((LinearMap.snd ℂ ℂ ℂ).comp (tautologicalFiber s).subtype).isLinear

@[simp] theorem tautologicalSouthTrivialization_apply (x : TautologicalTotal) :
    tautologicalSouthTrivialization x = (x.proj, x.snd.val.2) := rfl

def tautologicalTrivialization (b : Bool) :
    Bundle.Trivialization ℂ (Bundle.TotalSpace.proj : TautologicalTotal → BlowupSphere) :=
  if b then tautologicalSouthTrivialization else tautologicalNorthTrivialization

instance tautologicalTrivialization_isLinear (b : Bool) : (tautologicalTrivialization b).IsLinear ℂ := by
  cases b
  · exact tautologicalNorthTrivialization_isLinear
  · exact tautologicalSouthTrivialization_isLinear

theorem tautologicalTrivializations_cover (s : BlowupSphere) :
    s ∈ tautologicalNorthTrivialization.baseSet ∨ s ∈ tautologicalSouthTrivialization.baseSet :=
  blowupSphereCharts_cover s

end KnotHolonomy.Dots.Development.ImmersedCobordism
