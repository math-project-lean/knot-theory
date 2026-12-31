import KnotHolonomy.Family.RileyImplicitBranch
import KnotHolonomy.Family.SU2CharacterChamber

/-!
# A genuine smooth canonical character family on the open chamber

A unique scalar root is chosen at each parameter. Local analytic implicit
branches agree with this choice by the proved uniqueness, so the chosen
function and its canonical matrices are smooth throughout the whole open
chamber. Smoothness is not a field or a hypothesis of the family.
This is an actual presented-group family; no exterior connection is identified.
-/

set_option autoImplicit false
noncomputable section
namespace KnotHolonomy.Family.SU2SmoothCharacterFamily
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

abbrev SU2 := SU2Characters.SU2
abbrev CMatrix := SU2Characters.CMatrix

def chamber (m : ℕ) : Set ℝ :=
  Ioo (Real.arcsin (1 / (2 * (m : ℝ)))) (1 / (m : ℝ))

theorem chamber_isOpen (m : ℕ) : IsOpen (chamber m) := isOpen_Ioo

/-- Pointwise choice of the proved unique actual scalar root; default values
outside the open chamber have no claimed smoothness. -/
def physicalRoot (m : ℕ) (hm : 2 ≤ m) (θ : ℝ) : ℝ := by
  classical
  exact if h : θ ∈ chamber m then
    Classical.choose (riley_existsUnique_physical_root m hm h.1 h.2.le).exists
  else 0

theorem physicalRoot_spec (m : ℕ) (hm : 2 ≤ m) {θ : ℝ} (h : θ ∈ chamber m) :
    physicalRoot m hm θ ∈ Ioo (4 * Real.cos θ ^ 2 - 2) 2 ∧
      rileyF (m : ℤ) (4 * Real.cos θ ^ 2) (physicalRoot m hm θ) = 0 := by
  classical
  simp only [physicalRoot, dite_eq_left h]
  exact Classical.choose_spec (riley_existsUnique_physical_root m hm h.1 h.2.le).exists

/-- The local IFT input is constructed from the scalar root theorem. -/
def rootPoint (m : ℕ) (hm : 2 ≤ m) (θ : ℝ) (h : θ ∈ chamber m) :
    RileyImplicitBranch.Point m hm where
  theta := θ
  y := physicalRoot m hm θ
  birth_lt := h.1
  upper := h.2.le
  physical := (physicalRoot_spec m hm h).1
  root := (physicalRoot_spec m hm h).2

/-- Scalar uniqueness identifies the global choice with a genuine analytic
implicit branch on an actual neighborhood of every interior parameter. -/
theorem physicalRoot_eventually_eq_branch (m : ℕ) (hm : 2 ≤ m)
    {θ : ℝ} (h : θ ∈ chamber m) :
    physicalRoot m hm =ᶠ[𝓝 θ] (rootPoint m hm θ h).branch := by
  have he := (rootPoint m hm θ h).branch_eq_of_physical_root_eventually
  filter_upwards [he, (chamber_isOpen m).mem_nhds h] with t ht htc
  exact ht _ htc.1 htc.2.le (physicalRoot_spec m hm htc).1
    (physicalRoot_spec m hm htc).2

/-- The pointwise-selected root is actually analytic at every interior point. -/
theorem physicalRoot_contDiffAt_analytic (m : ℕ) (hm : 2 ≤ m)
    {θ : ℝ} (h : θ ∈ chamber m) : ContDiffAt ℝ ω (physicalRoot m hm) θ :=
  (rootPoint m hm θ h).branch_contDiffAt_analytic.congr_of_eventuallyEq
    (physicalRoot_eventually_eq_branch m hm h)

theorem physicalRoot_contDiffOn (m : ℕ) (hm : 2 ≤ m) :
    ContDiffOn ℝ ∞ (physicalRoot m hm) (chamber m) := by
  intro θ h
  exact ((physicalRoot_contDiffAt_analytic m hm h).of_le (by simp)).contDiffWithinAt

/-- The actual canonical partner matrix evaluated along the proved global root. -/
def partnerCurve (m : ℕ) (hm : 2 ≤ m) (θ : ℝ) : CMatrix :=
  SU2Characters.partnerMatrix θ (physicalRoot m hm θ)

theorem partnerCurve_eventually_eq (m : ℕ) (hm : 2 ≤ m)
    {θ : ℝ} (h : θ ∈ chamber m) :
    partnerCurve m hm =ᶠ[𝓝 θ] (rootPoint m hm θ h).canonicalPartnerCurve := by
  filter_upwards [physicalRoot_eventually_eq_branch m hm h] with t ht
  simp only [partnerCurve, RileyImplicitBranch.Point.canonicalPartnerCurve, ht]

theorem partnerCurve_contDiffAt_analytic (m : ℕ) (hm : 2 ≤ m)
    {θ : ℝ} (h : θ ∈ chamber m) : ContDiffAt ℝ ω (partnerCurve m hm) θ :=
  (rootPoint m hm θ h).canonicalPartnerCurve_contDiffAt_analytic.congr_of_eventuallyEq
    (partnerCurve_eventually_eq m hm h)

theorem partnerCurve_contDiffOn (m : ℕ) (hm : 2 ≤ m) :
    ContDiffOn ℝ ∞ (partnerCurve m hm) (chamber m) := by
  intro θ h
  exact ((partnerCurve_contDiffAt_analytic m hm h).of_le (by simp)).contDiffWithinAt

/-- Actual group homomorphisms on the whole open parameter interval. -/
def representation (m : ℕ) (hm : 2 ≤ m) (θ : chamber m) :
    CPresentation.Presented m →* SU2 :=
  SU2Representation.physicalRepresentation m hm θ.val (physicalRoot m hm θ.val)
    (rootPoint m hm θ.val θ.property).theta_pos
    (rootPoint m hm θ.val θ.property).theta_lt_half_pi.le
    (physicalRoot_spec m hm θ.property).1.1
    (physicalRoot_spec m hm θ.property).1.2
    (physicalRoot_spec m hm θ.property).2

theorem representation_meridian_matrix (m : ℕ) (hm : 2 ≤ m) (θ : chamber m) :
    (representation m hm θ (CPresentation.meridian m) : CMatrix) =
      SU2Characters.meridianMatrix θ.val := by
  let p := rootPoint m hm θ.val θ.property
  let hq := SU2Characters.coordinate_abs_lt_one p.theta_pos p.theta_lt_half_pi.le
    p.physical.1 p.physical.2
  exact congrArg (fun U : SU2 => (U : CMatrix))
    (SU2Representation.representation_meridian m hm θ.val (physicalRoot m hm θ.val)
      p.theta_pos p.theta_lt_half_pi.le hq p.root)

theorem representation_partner_matrix (m : ℕ) (hm : 2 ≤ m) (θ : chamber m) :
    (representation m hm θ (CPresentation.secondGenerator m) : CMatrix) =
      partnerCurve m hm θ.val := by
  let p := rootPoint m hm θ.val θ.property
  let hq := SU2Characters.coordinate_abs_lt_one p.theta_pos p.theta_lt_half_pi.le
    p.physical.1 p.physical.2
  exact congrArg (fun U : SU2 => (U : CMatrix))
    (SU2Representation.representation_secondGenerator m hm θ.val (physicalRoot m hm θ.val)
      p.theta_pos p.theta_lt_half_pi.le hq p.root)

theorem representation_noncommuting (m : ℕ) (hm : 2 ≤ m) (θ : chamber m) :
    representation m hm θ (CPresentation.meridian m) *
      representation m hm θ (CPresentation.secondGenerator m) ≠
    representation m hm θ (CPresentation.secondGenerator m) *
      representation m hm θ (CPresentation.meridian m) :=
  SU2Representation.representation_noncommute m hm θ.val (physicalRoot m hm θ.val)
    (rootPoint m hm θ.val θ.property).theta_pos
    (rootPoint m hm θ.val θ.property).theta_lt_half_pi.le
    (SU2Characters.coordinate_abs_lt_one
      (rootPoint m hm θ.val θ.property).theta_pos
      (rootPoint m hm θ.val θ.property).theta_lt_half_pi.le
      (physicalRoot_spec m hm θ.property).1.1 (physicalRoot_spec m hm θ.property).1.2)
    (physicalRoot_spec m hm θ.property).2

/-- Any actual noncommuting quotient representation with this trace is
conjugate to the member of the constructed smooth canonical family. -/
theorem representation_universal (m : ℕ) (hm : 2 ≤ m) (θ : chamber m)
    (ρ : CPresentation.Presented m →* SU2)
    (htrace : (ρ (CPresentation.meridian m) : CMatrix).trace = (2 * Real.cos θ.val : ℝ))
    (hnon : ρ (CPresentation.meridian m) * ρ (CPresentation.secondGenerator m) ≠
      ρ (CPresentation.secondGenerator m) * ρ (CPresentation.meridian m)) :
    ∃ Q : SU2, SU2CharacterChamber.conjugateRepresentation Q ρ = representation m hm θ := by
  let p := rootPoint m hm θ.val θ.property
  have hr := RileyRelatorDetection.noncommuting_representation_physical_root
    m hm ρ θ.val p.theta_pos p.theta_lt_half_pi.le htrace hnon
  obtain ⟨y, hy, huniq⟩ := riley_existsUnique_physical_root m hm θ.property.1 θ.property.2.le
  have hmix := (huniq _ hr).trans (huniq _ (physicalRoot_spec m hm θ.property)).symm
  exact SU2CharacterChamber.conjugate_to_root_representation m hm θ.val _
    p.theta_pos p.theta_lt_half_pi.le p.physical.1 p.physical.2 p.root ρ htrace hmix

end KnotHolonomy.Family.SU2SmoothCharacterFamily