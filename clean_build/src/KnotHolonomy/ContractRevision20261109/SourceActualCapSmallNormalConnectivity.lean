import KnotHolonomy.ContractRevision20261109.SourceActualCapNormalTubePair
import Mathlib.Analysis.Normed.Module.Connected

/-!
The actual common small normal tube around the original cap has a
path-connected punctured part. Its whole image is an OPEN neighborhood of
the entire original cap inside the SAME closed ball. No global cap
complement connectedness or covering is taken as an input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Function Filter Topology Metric
open scoped Topology InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapSmallNormalConnectivity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapOpenNormalTube SourceActualCapNormalTubePair
open SeifertRadialPushIn (ClosedBall4)

def puncturedNormalDisk (r : ℝ) : Set (ℝ × ℝ) := {z | z≠0 ∧ ‖z‖<r}

theorem puncturedNormalDisk_isPathConnected (r : ℝ) (hr : 0<r) :
    IsPathConnected (puncturedNormalDisk r) := by
  have hdim : 1<Module.rank ℝ (ℝ × ℝ) := by norm_num
  have hs : IsPathConnected (sphere (0 : ℝ × ℝ) 1) := isPathConnected_sphere hdim 0 (by norm_num)
  have hi : IsPathConnected (Ioo 0 r) :=
    (convex_Ioo 0 r).isPathConnected ⟨r/2,half_pos hr,half_lt_self hr⟩
  let f : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p => p.1 • p.2
  have hf : Continuous f := continuous_fst.smul continuous_snd
  have he : f '' (Ioo 0 r ×ˢ sphere (0 : ℝ × ℝ) 1)=puncturedNormalDisk r := by
    ext z
    constructor
    · rintro ⟨⟨s,v⟩,⟨hs, hv⟩,rfl⟩
      have hvn : ‖v‖=1 := mem_sphere_zero_iff_norm.mp hv
      have hn : ‖f (s,v)‖=s := by
        change ‖s • v‖=s
        rw [norm_smul,Real.norm_of_nonneg hs.1.le,hvn,mul_one]
      refine ⟨?_,by rw [hn];exact hs.2⟩
      intro hz
      rw [hz,norm_zero] at hn
      exact hs.1.ne' hn.symm
    · intro hz
      have hz0 : z≠0 := hz.1
      have hn : 0<‖z‖ := norm_pos_iff.mpr hz0
      refine ⟨(‖z‖,‖z‖⁻¹ • z),⟨⟨hn,hz.2⟩,?_⟩,?_⟩
      · rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
          inv_mul_cancel₀ hn.ne']
      · change ‖z‖ • (‖z‖⁻¹ • z)=z
        rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  rw [←he]
  exact (hi.prod hs).image' hf.continuousOn

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capSmallNormalPuncturedParameter :
    C(CapSurface x × puncturedNormalDisk (capPositiveTubeRadius x d),capPositiveOpenNormalDomain x d) where
  toFun a := ⟨(a.1,a.2.val),capPositiveTubeRadius_mem x d _ _ a.2.property.2.le⟩
  continuous_toFun :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem capSmallNormalPuncturedParameter_avoids
    (a : CapSurface x × puncturedNormalDisk (capPositiveTubeRadius x d)) :
    (capPositiveOpenNormalTube x d (capSmallNormalPuncturedParameter x d a)).val∉sourceCapDivisor x d := by
  rw [capPositiveOpenNormalTube_divisor_iff]
  exact a.2.property.1

def capSmallNormalPuncturedMap :
    C(CapSurface x × puncturedNormalDisk (capPositiveTubeRadius x d),SourceCapComplement x d) where
  toFun a := ⟨capPositiveOpenNormalTube x d (capSmallNormalPuncturedParameter x d a),
    capSmallNormalPuncturedParameter_avoids x d a⟩
  continuous_toFun := (continuous_subtype_val.comp
    ((capPositiveOpenNormalHomeomorph x d).continuous.comp
      (capSmallNormalPuncturedParameter x d).continuous)).subtype_mk _

def capSmallNormalPuncturedImage : Set (SourceCapComplement x d) := range (capSmallNormalPuncturedMap x d)

theorem capSmallNormalPuncturedImage_isPathConnected :
    IsPathConnected (capSmallNormalPuncturedImage x d) := by
  letI : PathConnectedSpace (CapSurface x) := SurfaceLocalGeometry.pathConnected
  letI : PathConnectedSpace (puncturedNormalDisk (capPositiveTubeRadius x d)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (puncturedNormalDisk_isPathConnected _ (capPositiveTubeRadius_pos x d))
  have h : IsPathConnected (univ : Set (CapSurface x × puncturedNormalDisk (capPositiveTubeRadius x d))) :=
    isPathConnected_univ
  simpa only [image_univ,capSmallNormalPuncturedImage] using
    h.image' (capSmallNormalPuncturedMap x d).continuous.continuousOn

def capSmallNormalImage : Set ClosedBall4 :=
  capPositiveOpenNormalTube x d '' {q : capPositiveOpenNormalDomain x d | ‖q.val.2‖<capPositiveTubeRadius x d}

theorem capSmallNormalImage_isOpen : IsOpen (capSmallNormalImage x d) := by
  have hm : IsOpenMap (capPositiveOpenNormalTube x d) :=
    (capOpenNormalImage_isOpen x d).isOpenEmbedding_subtypeVal.isOpenMap.comp
      (capPositiveOpenNormalHomeomorph x d).isOpenMap
  apply hm
  exact isOpen_lt ((continuous_snd.comp continuous_subtype_val).norm) continuous_const

theorem capSmallNormalImage_contains_cap (q : ClosedBall4) (hq : q.val∈sourceCapDivisor x d) :
    q∈capSmallNormalImage x d := by
  obtain ⟨p,hp⟩ := hq
  refine ⟨⟨(p,0),capPositiveOpenNormalDomain_zero x d p⟩,?_,?_⟩
  · change ‖(0 : ℝ × ℝ)‖<capPositiveTubeRadius x d
    simpa only [norm_zero] using capPositiveTubeRadius_pos x d
  · apply Subtype.ext
    rw [capPositiveOpenNormalTube_axis]
    exact hp

theorem capSmallNormalImage_punctured_iff (q : SourceCapComplement x d) :
    q.val∈capSmallNormalImage x d ↔ q∈capSmallNormalPuncturedImage x d := by
  constructor
  · rintro ⟨z,hz,hq⟩
    have hz0 : z.val.2≠0 := by
      intro he
      have hh := (capPositiveOpenNormalTube_divisor_iff x d z).mpr he
      rw [hq] at hh
      exact q.property hh
    refine ⟨(z.val.1,⟨z.val.2,hz0,hz⟩),?_⟩
    apply Subtype.ext
    exact hq
  · rintro ⟨a,rfl⟩
    exact ⟨⟨(a.1,a.2.val),capPositiveTubeRadius_mem x d _ _ a.2.property.2.le⟩,a.2.property.2,rfl⟩

#print axioms puncturedNormalDisk_isPathConnected
#print axioms capSmallNormalPuncturedImage_isPathConnected
#print axioms capSmallNormalImage_isOpen
#print axioms capSmallNormalImage_punctured_iff
end KnotHolonomy.ContractRevision20261109.SourceActualCapSmallNormalConnectivity
