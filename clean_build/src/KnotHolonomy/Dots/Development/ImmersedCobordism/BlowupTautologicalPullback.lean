import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalProjectedConnection
import Mathlib.Geometry.Manifold.VectorBundle.Pullback

/-! # The genuine tautological pullback line over the actual local blow-up -/
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupSphereSmoothMap :
    ContMDiffMap 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) LocalBlowup BlowupSphere ∞ :=
  ⟨localBlowupSphere, localBlowupSphere_smooth⟩

abbrev BlowupLineFiber :=
  (blowupSphereSmoothMap : LocalBlowup → BlowupSphere) *ᵖ
    (fun s : BlowupSphere => tautologicalFiber s)

instance blowupLineFiberNormedAddCommGroup (x : LocalBlowup) :
    NormedAddCommGroup (BlowupLineFiber x) :=
  inferInstanceAs (NormedAddCommGroup (tautologicalFiber (localBlowupSphere x)))

instance blowupLineFiberNormedSpaceComplex (x : LocalBlowup) :
    NormedSpace ℂ (BlowupLineFiber x) :=
  inferInstanceAs (NormedSpace ℂ (tautologicalFiber (localBlowupSphere x)))

instance blowupLineFiberNormedSpaceReal (x : LocalBlowup) :
    NormedSpace ℝ (BlowupLineFiber x) :=
  inferInstanceAs (NormedSpace ℝ (tautologicalFiber (localBlowupSphere x)))

abbrev BlowupLineTotal := Bundle.TotalSpace ℂ BlowupLineFiber

def blowupLineTrivialization (b : Bool) :
    Bundle.Trivialization ℂ (Bundle.TotalSpace.proj : BlowupLineTotal → LocalBlowup) :=
  (tautologicalTrivialization b).pullback blowupSphereSmoothMap

instance blowupLineTrivialization_memAtlas (b : Bool) :
    MemTrivializationAtlas (blowupLineTrivialization b) :=
  ⟨⟨tautologicalTrivialization b, inferInstance, rfl⟩⟩

theorem blowupLineFiber_finrank (x : LocalBlowup) :
    Module.finrank ℂ (BlowupLineFiber x) = 1 :=
  tautologicalFiber_finrank (localBlowupSphere x)

theorem blowupLineTotal_vector_smooth :
    ContMDiff (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun x : BlowupLineTotal => x.snd.val) := by
  intro x
  have hp := Bundle.contMDiff_proj (F := ℂ) (IB := 𝓘(ℝ, ℂ × ℂ)) (n := ∞) BlowupLineFiber
  have hs := localBlowupSphere_smooth.comp hp
  rcases tautologicalTrivializations_cover (localBlowupSphere x.proj) with hn | ht
  · have hx : x ∈ (blowupLineTrivialization false).source := hn
    have he := ((blowupLineTrivialization false).contMDiffOn
      (IB := 𝓘(ℝ, ℂ × ℂ)) (n := ∞)).contMDiffAt
      ((blowupLineTrivialization false).open_source.mem_nhds hx)
    have hf : ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun q : BlowupLineTotal => q.snd.val.1) x := he.snd
    have hl := ((contMDiffOn_of_mem_maximalAtlas northSphereChart_mem_maximalAtlas).contMDiffAt
      (northSphereChart.open_source.mem_nhds hn)).comp x (hs x)
    have hpoly : ContDiff ℝ ∞ (fun v : ℂ × ℂ => (v.1, v.1 * v.2)) :=
      contDiff_fst.prodMk (contDiff_fst.mul contDiff_snd)
    apply (hpoly.contMDiff.contMDiffAt.comp x (hf.prodMk_space hl)).congr_of_eventuallyEq
    filter_upwards [((blowupLineTrivialization false).open_source.mem_nhds hx)] with q hq
    exact (tautological_north_value (localBlowupSphere q.proj) hq q.snd).symm
  · have hx : x ∈ (blowupLineTrivialization true).source := ht
    have he := ((blowupLineTrivialization true).contMDiffOn
      (IB := 𝓘(ℝ, ℂ × ℂ)) (n := ∞)).contMDiffAt
      ((blowupLineTrivialization true).open_source.mem_nhds hx)
    have hf : ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun q : BlowupLineTotal => q.snd.val.2) x := he.snd
    have hl := ((contMDiffOn_of_mem_maximalAtlas southSphereChart_mem_maximalAtlas).contMDiffAt
      (southSphereChart.open_source.mem_nhds ht)).comp x (hs x)
    have hpoly : ContDiff ℝ ∞ (fun v : ℂ × ℂ => (v.2 * v.1, v.1)) :=
      (contDiff_snd.mul contDiff_fst).prodMk contDiff_fst
    apply (hpoly.contMDiff.contMDiffAt.comp x (hf.prodMk_space hl)).congr_of_eventuallyEq
    filter_upwards [((blowupLineTrivialization true).open_source.mem_nhds hx)] with q hq
    exact (tautological_south_value (localBlowupSphere q.proj) hq q.snd).symm

def blowupLineSectionTotal (σ : ∀ x : LocalBlowup, BlowupLineFiber x)
    (x : LocalBlowup) : BlowupLineTotal := ⟨x, σ x⟩

def blowupLineSectionValue (σ : ∀ x : LocalBlowup, BlowupLineFiber x)
    (x : LocalBlowup) : ℂ × ℂ := (σ x).val

theorem blowupLineSectionValue_mdifferentiableAt
    (σ : ∀ x : LocalBlowup, BlowupLineFiber x) (x : LocalBlowup)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ))
      (blowupLineSectionTotal σ) x) :
    MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ) x :=
  ((blowupLineTotal_vector_smooth (blowupLineSectionTotal σ x)).mdifferentiableAt
    (by simp)).comp x hσ

end KnotHolonomy.Dots.Development.ImmersedCobordism
