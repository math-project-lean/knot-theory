import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalProjectorMap

/-! # Ambient regularity of genuine sections of the actual smooth line bundle -/
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem tautologicalTotal_vector_smooth :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun x : TautologicalTotal => x.snd.val) := by
  intro x
  have hp := Bundle.contMDiff_proj (F := ℂ) (IB := 𝓘(ℝ, ℂ)) (n := ∞) (fun s : BlowupSphere => tautologicalFiber s)
  rcases tautologicalTrivializations_cover x.proj with hn | hs
  · have hx : x ∈ (tautologicalTrivialization false).source := hn
    have ht := ((tautologicalTrivialization false).contMDiffOn (IB := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
      ((tautologicalTrivialization false).open_source.mem_nhds hx)
    have hf : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun q : TautologicalTotal => q.snd.val.1) x := ht.snd
    have hl := ((contMDiffOn_of_mem_maximalAtlas northSphereChart_mem_maximalAtlas).contMDiffAt
      (northSphereChart.open_source.mem_nhds hn)).comp x (hp x)
    have hpoly : ContDiff ℝ ∞ (fun v : ℂ × ℂ => (v.1, v.1 * v.2)) :=
      contDiff_fst.prodMk (contDiff_fst.mul contDiff_snd)
    apply (hpoly.contMDiff.contMDiffAt.comp x (hf.prodMk_space hl)).congr_of_eventuallyEq
    filter_upwards [((tautologicalTrivialization false).open_source.mem_nhds hx)] with q hq
    exact (tautological_north_value q.proj hq q.snd).symm
  · have hx : x ∈ (tautologicalTrivialization true).source := hs
    have ht := ((tautologicalTrivialization true).contMDiffOn (IB := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
      ((tautologicalTrivialization true).open_source.mem_nhds hx)
    have hf : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun q : TautologicalTotal => q.snd.val.2) x := ht.snd
    have hl := ((contMDiffOn_of_mem_maximalAtlas southSphereChart_mem_maximalAtlas).contMDiffAt
      (southSphereChart.open_source.mem_nhds hs)).comp x (hp x)
    have hpoly : ContDiff ℝ ∞ (fun v : ℂ × ℂ => (v.2 * v.1, v.1)) :=
      (contDiff_snd.mul contDiff_fst).prodMk contDiff_fst
    apply (hpoly.contMDiff.contMDiffAt.comp x (hf.prodMk_space hl)).congr_of_eventuallyEq
    filter_upwards [((tautologicalTrivialization true).open_source.mem_nhds hx)] with q hq
    exact (tautological_south_value q.proj hq q.snd).symm

def tautologicalSectionTotal (σ : ∀ s : BlowupSphere, tautologicalFiber s) (s : BlowupSphere) : TautologicalTotal :=
  ⟨s, σ s⟩

def tautologicalSectionValue (σ : ∀ s : BlowupSphere, tautologicalFiber s) (s : BlowupSphere) : ℂ × ℂ :=
  (σ s).val

theorem tautologicalSectionValue_mdifferentiableAt
    (σ : ∀ s : BlowupSphere, tautologicalFiber s) (s : BlowupSphere)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (tautologicalSectionTotal σ) s) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (tautologicalSectionValue σ) s :=
  ((tautologicalTotal_vector_smooth (tautologicalSectionTotal σ s)).mdifferentiableAt (by simp)).comp s hσ

end KnotHolonomy.Dots.Development.ImmersedCobordism
