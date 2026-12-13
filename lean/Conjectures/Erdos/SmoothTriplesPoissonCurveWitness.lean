import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open scoped BigOperators Interval
open Finset Set MeasureTheory Complex Polynomial

namespace Conjectures.Erdos.PoissonCertificate

def sumInt (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumInt f n + f n

theorem sumInt_eq (f : ℕ → ℤ) (n : ℕ) :
    sumInt f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt, sum_range_succ, ih]

def sumFast (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  sumInt (fun j => sumInt (fun i => f (16 * j + i)) 16) (n / 16) +
    sumInt (fun i => f (16 * (n / 16) + i)) (n % 16)

theorem sumFast_eq (f : ℕ → ℤ) (n : ℕ) :
    sumFast f n = ∑ i ∈ range n, f i := by
  have split (m k : ℕ) : sumInt f (m + k) =
      sumInt f m + sumInt (fun i => f (m + i)) k := by
    induction k with
    | zero => simp [sumInt]
    | succ k ih =>
      rw [Nat.add_succ, sumInt, ih, sumInt, add_assoc]
  have blocks (j : ℕ) :
      sumInt (fun k => sumInt (fun i => f (16 * k + i)) 16) j = sumInt f (16 * j) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [sumInt, ih, Nat.mul_succ, split]
  rw [sumFast, blocks, ← split, Nat.div_add_mod, sumInt_eq]

-- The integer coefficient tables are in ascending order and grouped in blocks of 16.
-- After scaling, they represent P, (X + 1)P, P(2 + (X + 1)P), and
-- the quotient of P by X + 1. The remainder is 9009485 / 100000000.
def a : Array (Array ℤ) := #[
  #[12629573, 1723483, -3607449, -780218, 2031985, 444836, -1401716, -283106, 1065577, 191468, -857354, -134078, 715934, 95601, -613708, -68501],
  #[536415, 48688, -475951, -33776, 427377, 22287, -387511, -13266, 354212, 6070, -325986, -254, 301761, -4499, -280745, 8422],
  #[262343, -11686, -246097, 14421, 231651, -16726, -218723, 18680, 207085, -20343, -196556, 21764, 186984, -22982, -178244, 24030],
  #[170234, -24932, -162865, 25711, 156064, -26384, -149767, 26966, 143921, -27469, -138478, 27905, 133400, -28281, -128649, 28606],
  #[124195, -28885, -120012, 29126, 116074, -29331, -112362, 29507, 108855, -29656, -105538, 29781, 102395, -29885, -99413, 29972],
  #[96579, -30042, -93882, 30098, 91313, -30141, -88862, 30173, 86522, -30196, -84284, 30210, 82143, -30217, -80091, 30217],
  #[78122, -30211, -76233, 30201, 74417, -30186, -72671, 30167, 70990, -30146, -69370, 30122, 67808, -30096, -66300, 30068],
  #[64844, -30039, -63436, 30009, 62074, -29979, -60755, 29948, 59478, -29917, -58239, 29887, 57037, -29857, -55870, 29828],
  #[54735, -29800, -53632, 29773, 52559, -29747, -51513, 29723, 50494, -29701, -49500, 29681, 48530, -29663, -47583, 29647],
  #[46657, -29634, -45750, 29624, 44863, -29616, -43994, 29612, 43141, -29611, -42303, 29613, 41481, -29619, -40671, 29630],
  #[39874, -29644, -39089, 29663, 38314, -29687, -37548, 29716, 36791, -29750, -36040, 29790, 35295, -29836, -34555, 29889],
  #[33818, -29950, -33083, 30018, 32348, -30094, -31611, 30180, 30871, -30276, -30125, 30382, 29371, -30501, -28605, 30634],
  #[27825, -30781, -27025, 30945, 26201, -31129, -25346, 31335, 24452, -31566, -23507, 31827, 22497, -32125, -21400, 32465],
  #[20185, -32860, -18805, 33322, 17178, -33874, -15153, 34543, 12391, -35347, -7866, 35759] ]
def u : Array (Array ℤ) := #[
  #[12629573, 14353056, -1883966, -4387667, 1251767, 2476821, -956880, -1684822, 782471, 1257045, -665886, -991432, 581856, 811535, -518107, -682209],
  #[467914, 585103, -427263, -509727, 393601, 449664, -365224, -400777, 340946, 360282, -319916, -326240, 301507, 297262, -285244, -272323],
  #[270765, 250657, -257783, -231676, 246072, 214925, -235449, -200043, 225765, 186742, -216899, -174792, 208748, 164002, -201226, -154214],
  #[194264, 145302, -187797, -137154, 181775, 129680, -176151, -122801, 170887, 116452, -165947, -110573, 161305, 105119, -156930, -100043],
  #[152801, 95310, -148897, -90886, 145200, 86743, -141693, -82855, 138362, 79199, -135194, -75757, 132176, 72510, -129298, -69441],
  #[126551, 66537, -123924, -63784, 121411, 61172, -119003, -58689, 116695, 56326, -114480, -54074, 112353, 51926, -110308, -49874],
  #[108339, 47911, -106444, -46032, 104618, 44231, -102857, -42504, 101157, 40844, -99516, -39248, 97930, 37712, -96396, -36232],
  #[94912, 34805, -93475, -33427, 92083, 32095, -90734, -30807, 89426, 29561, -88156, -28352, 86924, 27180, -85727, -26042],
  #[84563, 24935, -83432, -23859, 82332, 22812, -81260, -21790, 80217, 20793, -79201, -19819, 78211, 18867, -77246, -17936],
  #[76304, 17023, -75384, -16126, 74487, 15247, -73610, -14382, 72753, 13530, -71914, -12690, 71094, 11862, -70290, -11041],
  #[69504, 10230, -68733, -9426, 67977, 8627, -67235, -7832, 66507, 7041, -65790, -6250, 65085, 5459, -64391, -4666],
  #[63707, 3868, -63033, -3065, 62366, 2254, -61705, -1431, 61051, 595, -60401, 257, 59753, -1130, -59106, 2029],
  #[58459, -2956, -57806, 3920, 57146, -4928, -56475, 5989, 55787, -7114, -55073, 8320, 54324, -9628, -53525, 11065],
  #[52650, -12675, -51665, 14517, 50500, -16696, -49027, 19390, 46934, -22956, -43213, 27893, 35759] ]
def c : Array (Array ℤ) := #[
  #[2685420714162329, 547736422887847, -766106778601747, -276336681750827, 435905114730261, 174487263119153, -304398284946636, -122908751005286, 234240259064223, 92328366193537, -190664764415156, -72340313886310, 160955122013814, 58379884010848, -139383410531564, -48150008934482],
  #[122995360080533, 40375888775935, -110112926639446, -34297343289272, 99713105385454, 29433898907260, -91136325009122, -25468587596062, 83938225494172, 22183919928244, -77808279879917, -19426356729927, 72523297985890, 17084522444562, -67918048425931, -15075275353947],
  #[63868231126651, 13336229510987, -60277904154038, -11819186584866, 57072362567919, 10486704688385, -54192280422082, -9308701792214, 51589611423721, 8261523521615, -49226128353751, -7325836463345, 47069641483471, 6485841499693, -45093616877310, -5728201172368],
  #[43276420561364, 5042559068940, -41599024802972, -4419439435020, 40045881723930, 3851365059554, -38603271194348, -3331768664636, 37259837240703, 2855220945901, -36005238887419, -2416586169343, 34831350919027, 2012238349199, -33729908368606, -1638237163212],
  #[32694453637717, 1291822614049, -31719324437326, -969772749512, 30798920704507, 670283707745, -29929054167183, -390676483451, 29105200094209, 129405821315, -28324058294174, 115096410294, 27582113673977, -344364404941, -26876519641852, 560049419136],
  #[26204461292315, -762868639201, -25563466865717, 954127187029, 24951575223156, -1134599712598, -24366560348472, 1305278921012, 23806886711536, -1467064572182, -23270579005674, 1620433412236, 22756502601286, -1766192328944, -22262898891032, 1904752449784],
  #[21788405220194, -2036695035754, -21332352905776, 2162726872478, 20893214314793, -2282964389389, -20470277505861, 2397867583745, 20062425435666, -2508154101692, -19668798659964, 2613845151316, 19288689853677, -2715367891657, -18921208053904, 2812942568258],
  #[18565889570811, -2906956364641, -18221849375723, 2997613662925, 17888625924506, -3085292330906, -17565559996187, 3169936940909, 17252390008752, -3251880483134, -16948228028067, 3331528431129, 16652864216271, -3408768355763, -16365817237008, 3483943150126],
  #[16086423207887, -3557202351291, -15814671213287, 3628615602889, 15550104410032, -3698286912668, -15292036470206, 3766579168748, 15040479277066, -3833557971644, -14794981197119, 3899324395347, 14555308535822, -3963956716744, -14321227566437, 4027526769675],
  #[14092279210401, -4090356712043, -13868029209736, 4152553538228, 13648696498536, -4213914789962, -13433800908619, 4274971275555, 13222932451373, -4335599460479, -13015837442711, 4395872399799, 12812727336067, -4456026100359, -12612725146968, 4516423887934],
  #[12416075428091, -4576644767337, -12222501148864, 4637189956176, 12031590244144, -4698151886988, -11843116628952, 4759602291914, 11657074252871, -4821579969653, -11472782763709, 4884424457689, 11290256086604, -4948188003852, -11109267640157, 5013160057925],
  #[10929389211460, -5079663022180, -10750420440650, 5147551111194, 10571882981200, -5217148041862, -10393337409750, 5289013851982, 10214605362345, -5363239570537, -10035015785417, 5439964422753, 9854106510467, -5519987801847, -9671045710703, 5603725766643],
  #[9485409727404, -5691329242956, -9295842116665, 5783729483713, 9101498242571, -5881842455131, -8900876070013, 5986452558047, 8692216755033, -6098628792217, -8472873885930, 6220037694036, 8239791471839, -6352918506871, -7988165825585, 6499356573515],
  #[7711089796616, -6663606478454, -7398213403996, 6850336118630, 7031236029892, -7067949290034, -6576450813092, 7328243951560, 5957625133750, -7647330456260, -4942620047184, 7940477112974, 3156007453678, -203271614652, -2081218887148, 201734851292],
  #[1730199721536, -201595759242, -1521791655599, 201609737271, 1373959301440, -201516313684, -1259601062035, 201253824421, 1166481467128, -200815051012, -1088046297415, 200209414557, 1020378344353, -199450976673, -960950182568, 198554419710],
  #[908036042540, -197533642364, -860404889863, 196401200109, 817147454985, -195168382331, -777572850735, 193845256041, 741143578993, -192440746097, -707432970383, 190962869749, 676096756930, -189418633484, -646852834836, 187814412600],
  #[619467164367, -186155893999, -593743236014, 184448212876, 569514527544, -182696027996, -546638624659, 180903475497, 524992582203, -179074365417, -504469692481, 177212203823, 484976753391, -175320005835, -466431556641, 173400734187],
  #[448761576458, -171456943618, -431902240745, 169491079483, 415795939372, -167505310310, -400390900309, 165501730721, 385640662554, -163482030674, -371502979959, 161448038647, 357939783487, -159401315539, -344916276805, 157343311217],
  #[332400785743, -155275346433, -320364272920, 153198674796, 308780125738, -151114408814, -297623902660, 149023579522, 286872938205, -146927195177, -276506353866, 144826128156, 266504891448, -142721145242, -256850615398, 140613095108],
  #[247526911345, -138502635569, -238518212523, 136390468701, 229810085493, -134277129113, -221389025939, 132163161963, 213242424385, -130049027707, -205358422703, 127935191363, 197725959297, -125822166009, -190334650680, 123710266412],
  #[183174679630, -121599832694, -176236841236, 119491191460, 169512386569, -117384648399, -162993214811, 115280409473, 156671602664, -113178721058, -150540251465, 111079812917, 144592273190, -108983846684, -138821124202, 106890989708],
  #[133220659783, -104801370441, -127785059746, 102715094874, 122508753934, -100632243350, -117386421672, 98552931004, 112413176389, -96477153923, -107584238796, 94404970382, 102895126639, -92336447973, -98341635961, 90271551883],
  #[93919651480, -88210259198, -89625283232, 86152628668, 85454968125, -84098564409, -81405220478, 82048008420, 77472758962, -80000882906, -73654435478, 77957085088, 69947239885, -75916546287, -66348423360, 73879190726],
  #[62855415131, -71844819091, -59465576160, 69813329258, 56176591937, -67784550123, -52986272638, 65758384654, 49892524725, -63734593391, -46893316857, 61713048483, 43986989025, -59693457505, -41171733324, 57675642658],
  #[38445984675, -55659350315, -35808361655, 53644337187, 33257589129, -51630296547, -30792448397, 49617037739, 28412017647, -47604245349, -26115414707, 45591591177, 23901939304, -43578732752, -21771142355, 41565267033],
  #[19722637404, -39550902196, -17756281998, 37535314418, 15872244219, -35518032195, -14070836261, 33498684277, 12352637955, -31476905577, -10718635615, 29452273939, 9170242972, -27424318814, -7709132639, 25392794073],
  #[6337688875, -23357342967, -5058925772, 21317676838, 3876673019, -19273675781, -2795766012, 17225529314, 1822514226, -15173697188, -965117516, 13119271456, 234268329, -11064632099, 355439407, 9013977039],
  #[-783946917, -6975771781, 1021809387, 4967180013, -1023814248, -3028633378, 716145493, 1278706081] ]
def b : Array (Array ℤ) := #[
  #[3620088, -1896605, -1710844, 930626, 1101359, -656523, -745193, 462087, 603490, -412022, -445332, 311254, 404680, -309079, -304629, 236128],
  #[300287, -251599, -224352, 190576, 236801, -214514, -172997, 159731, 194481, -188411, -137575, 137321, 164440, -168939, -111806, 120228],
  #[142115, -153801, -92296, 106717, 124934, -141660, -77063, 95743, 111342, -131685, -64871, 86635, 100349, -123331, -54913, 78943],
  #[91291, -116223, -46642, 72353, 83711, -110095, -39672, 66638, 77283, -104752, -33726, 61631, 71769, -100050, -28599, 57205],
  #[66990, -95875, -24137, 53263, 62811, -92142, -20220, 49727, 59128, -88784, -16754, 46535, 55860, -85745, -13668, 43640],
  #[52939, -82981, -10901, 40999, 50314, -80455, -8407, 38580, 47942, -78138, -6146, 36356, 45787, -76004, -4087, 34304],
  #[43818, -74029, -2204, 32405, 42012, -72198, -473, 30640, 40350, -70496, 1126, 28996, 38812, -68908, 2608, 27460],
  #[37384, -67423, 3987, 26022, 36052, -66031, 5276, 24672, 34806, -64723, 6484, 23403, 33634, -63491, 7621, 22207],
  #[32528, -62328, 8696, 21077, 31482, -61229, 9716, 20007, 30487, -60188, 10688, 18993, 29537, -59200, 11617, 18030],
  #[28627, -58261, 12511, 17113, 27750, -57366, 13372, 16240, 26901, -56512, 14209, 15404, 26077, -55696, 15025, 14605],
  #[25269, -54913, 15824, 13839, 24475, -54162, 16614, 13102, 23689, -53439, 17399, 12391, 22904, -52740, 18185, 11704],
  #[22114, -52064, 18981, 11037, 21311, -51405, 19794, 10386, 20485, -50761, 20636, 9746, 19625, -50126, 21521, 9113],
  #[18712, -49493, 22468, 8477, 17724, -48853, 23507, 7828, 16624, -48190, 24683, 7144, 15353, -47478, 26078, 6387],
  #[13798, -46658, 27853, 5469, 11709, -45583, 30430, 4113, 8278, -43625, 35759] ]

def entry (d : Array (Array ℤ)) (i : ℕ) : ℤ := (d[i / 16]?.getD #[])[i % 16]?.getD 0

def scale : ℤ := 100000000

def sineSign (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

-- The cosine moments on the right semicircle, rounded down at scale 100000000.
def moment (n : ℕ) : ℤ :=
  if n = 0 then 314159265 else 200000000 * sineSign n / (n : ℤ)

def totalAbs (d : Array (Array ℤ)) (n : ℕ) := sumFast (fun i => |entry d i|) n

def squares (d : Array (Array ℤ)) (n : ℕ) := sumFast (fun i => entry d i ^ 2) n

def halfEnergy (d : Array (Array ℤ)) (n : ℕ) :=
  sumFast (fun j => sumFast (fun i => entry d i * entry d j * moment (j - i)) j) n * 2 +
    squares d n * moment 0

def halfLinear :=
  2 * sumFast (fun j => entry b j * moment (j + 1)) 219 + 9009485 * moment 0

theorem abs_a : totalAbs a 220 ≤ 40000000 := by decide +kernel
theorem abs_u : totalAbs u 221 ≤ 67000000 := by decide +kernel
theorem abs_c : totalAbs c 440 ≤ 10000000000000000 := by decide +kernel
theorem abs_b : totalAbs b 219 ≤ 26000000 := by decide +kernel


noncomputable def zeta (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)

theorem norm_zeta (t : ℝ) : ‖zeta t‖ = 1 := by
  simp [zeta, Complex.norm_exp]

noncomputable def series (n : ℕ) (v : ℕ → ℝ) (z : ℂ) :=
  ∑ i ∈ range n, (v i : ℂ) * z ^ i

theorem norm_series (n : ℕ) (v : ℕ → ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖series n v z‖ ≤ ∑ i ∈ range n, |v i| := by
  unfold series
  exact (norm_sum_le _ _).trans_eq (by simp [norm_pow, hz, Real.norm_eq_abs])

theorem zeta_pow (t : ℝ) (j : ℕ) : zeta t ^ j = zeta ((j : ℝ) * t) := by
  rw [zeta, ← Complex.exp_nat_mul, zeta]
  push_cast
  ring_nf

theorem zeta_re (t : ℝ) : (zeta t).re = Real.cos t := by
  simp [zeta, Complex.exp_ofReal_mul_I_re]

theorem zeta_conj (t : ℝ) : star (zeta t) = zeta (-t) := by
  rw [Complex.star_def, zeta, ← Complex.exp_conj, zeta]
  simp [map_mul, Complex.conj_I]

theorem zeta_add (t s : ℝ) : zeta (t + s) = zeta t * zeta s := by
  simp [zeta, add_mul, Complex.exp_add]

-- Each pair of distinct frequencies contributes one cosine term and its conjugate.
theorem norm_series_sq (v : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    ‖series n v (zeta t)‖ ^ 2 =
      ∑ j ∈ range n, (v j ^ 2 + 2 * ∑ i ∈ range j,
        v i * v j * Real.cos (((j - i : ℕ) : ℝ) * t)) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [sum_range_succ]
    have he : series (n + 1) v (zeta t) = series n v (zeta t) + (v n : ℂ) * zeta t ^ n :=
      sum_range_succ _ _
    rw [he]
    have ha (x y : ℂ) : ‖x+y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (x * star y).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [ha, ih]
    have hy : ‖(v n : ℂ) * zeta t ^ n‖ ^ 2 = v n ^ 2 := by
      simp [norm_pow, norm_zeta, sq_abs]
    rw [hy, add_assoc]
    congr 1
    suffices h : (series n v (zeta t) * star ((v n : ℂ) * zeta t ^ n)).re =
        ∑ i ∈ range n, v i * v n * Real.cos (((n - i : ℕ) : ℝ) * t) by rw [h]
    unfold series
    rw [sum_mul]
    change Complex.reAddGroupHom (∑ i ∈ range n, _) = _
    rw [map_sum]
    apply sum_congr rfl
    intro i hi
    have hni : i ≤ n := (mem_range.mp hi).le
    have hs : (i : ℝ) * t + -((n : ℝ) * t) = -(((n - i : ℕ) : ℝ) * t) := by
      rw [Nat.cast_sub hni]
      ring
    have ht : zeta t ^ i * star (zeta t ^ n) = zeta (-(((n - i : ℕ) : ℝ) * t)) := by
      rw [zeta_pow, show star (zeta t ^ n) = zeta (-((n : ℝ) * t)) by
        rw [zeta_pow, zeta_conj], ← zeta_add, hs]
    change ((v i : ℂ) * zeta t ^ i * star ((v n : ℂ) * zeta t ^ n)).re = _
    rw [Complex.star_def, map_mul]
    rw [show (v i : ℂ) * zeta t ^ i * ((starRingEnd ℂ) (v n : ℂ) * (starRingEnd ℂ) (zeta t ^ n)) =
      (v i : ℂ) * (v n : ℂ) * (zeta t ^ i * star (zeta t ^ n)) by simp; ring]
    rw [ht, ← Complex.ofReal_mul, Complex.re_ofReal_mul, zeta_re, Real.cos_neg]

theorem integral_cos_nat (l : ℝ) (n : ℕ) :
    (∫ t in (-l)..l, Real.cos ((n : ℝ) * t)) =
      if n = 0 then 2 * l else 2 * Real.sin ((n : ℝ) * l) / n := by
  by_cases h : n = 0
  · subst n
    simp
    ring
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left Real.cos hn, integral_cos, ite_eq_right h]
    rw [mul_neg, Real.sin_neg]
    ring

theorem sin_half_nat (n : ℕ) :
    Real.sin ((n : ℝ) * (Real.pi / 2)) = (sineSign n : ℝ) := by
  have he : (n : ℝ) * (Real.pi / 2) =
      (n % 4 : ℕ) * (Real.pi / 2) + (n / 4 : ℕ) * (2 * Real.pi) := by
    have h := Nat.mod_add_div n 4
    have hh : ((n % 4 : ℕ) : ℝ) + 4 * ((n / 4 : ℕ) : ℝ) = n := by exact_mod_cast h
    rw [← hh]
    ring
  rw [he, Real.sin_add_nat_mul_two_pi]
  have hn : n % 4 < 4 := Nat.mod_lt _ (by decide)
  have h2 : n % 4 % 2 = n % 2 := Nat.mod_mod_of_dvd _ (by decide)
  unfold sineSign
  interval_cases h : n % 4 <;> rw [← h2] <;> norm_num
  · rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  · rw [show (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]

noncomputable def cosineIntegral (l : ℝ) (n : ℕ) :=
  ∫ t in (-l)..l, Real.cos ((n : ℝ) * t)

theorem integral_energy (l : ℝ) (n : ℕ) (v : ℕ → ℝ) :
    (∫ t in (-l)..l, ‖series n v (zeta t)‖ ^ 2) =
      2 * l * (∑ j ∈ range n, v j ^ 2) +
        2 * ∑ j ∈ range n, ∑ i ∈ range j, v i * v j * cosineIntegral l (j - i) := by
  simp_rw [norm_series_sq]
  have hterm (j : ℕ) :
      (∫ t in (-l)..l, (v j ^ 2 + 2 * ∑ i ∈ range j,
        v i * v j * Real.cos (((j - i : ℕ) : ℝ) * t))) =
        (l - -l) * v j ^ 2 + 2 * ∑ i ∈ range j, v i * v j * cosineIntegral l (j - i) := by
    have hf : Continuous (fun t : ℝ => 2 * ∑ i ∈ range j,
        v i * v j * Real.cos (((j - i : ℕ) : ℝ) * t)) := by fun_prop
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_finsetSum
      (fun i _ => Continuous.intervalIntegrable
        (show Continuous (fun t : ℝ => v i * v j * Real.cos (((j - i : ℕ) : ℝ) * t)) by fun_prop) _ _)]
    simp_rw [intervalIntegral.integral_const_mul, cosineIntegral]
  rw [intervalIntegral.integral_finsetSum (fun j _ => Continuous.intervalIntegrable
    (show Continuous (fun t : ℝ => v j ^ 2 + 2 * ∑ i ∈ range j,
      v i * v j * Real.cos (((j - i : ℕ) : ℝ) * t)) by fun_prop) _ _)]
  simp_rw [hterm]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  ring

theorem full_energy (n : ℕ) (v : ℕ → ℝ) :
    (∫ t in (-Real.pi)..Real.pi, ‖series n v (zeta t)‖ ^ 2) =
      2 * Real.pi * (∑ j ∈ range n, v j ^ 2) := by
  rw [integral_energy]
  suffices h : (∑ j ∈ range n, ∑ i ∈ range j,
      v i * v j * cosineIntegral Real.pi (j - i)) = 0 by rw [h, mul_zero, add_zero]
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro i hi
  have hij := mem_range.mp hi
  rw [cosineIntegral, integral_cos_nat]
  simp [Nat.sub_ne_zero_of_lt hij, Real.sin_nat_mul_pi]


theorem moment_error (k : ℕ) :
    |cosineIntegral (Real.pi / 2) k - (moment k : ℝ) / 100000000| ≤ 1 / 100000000 := by
  rw [cosineIntegral, integral_cos_nat]
  by_cases h : k = 0
  · subst k
    norm_num [moment, abs_le]
    constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
  · rw [ite_eq_right h, sin_half_nat, moment, ite_eq_right h]
    have hi : 0 < (k : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hr : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hlo := Int.ediv_mul_le (200000000 * sineSign k) hi.ne'
    have hhi := Int.lt_ediv_add_one_mul_self (200000000 * sineSign k) hi
    have hlo' : (((200000000 * sineSign k / (k : ℤ) : ℤ) : ℝ)) * k ≤
        200000000 * (sineSign k : ℝ) := by exact_mod_cast hlo
    have hhi' : 200000000 * (sineSign k : ℝ) <
        ((((200000000 * sineSign k / (k : ℤ) : ℤ) : ℝ)) + 1) * k := by exact_mod_cast hhi
    rw [abs_le]
    constructor
    · have hh := (le_div_iff₀ hr).2 hlo'
      linarith [show 2 * (sineSign k : ℝ) / k * 100000000 =
        200000000 * (sineSign k : ℝ) / k by ring]
    · have hh := (div_lt_iff₀ hr).2 hhi'
      linarith [show 2 * (sineSign k : ℝ) / k * 100000000 =
        200000000 * (sineSign k : ℝ) / k by ring]

theorem integral_real_series (l : ℝ) (n : ℕ) (v : ℕ → ℝ) :
    (∫ t in (-l)..l, (zeta t * series n v (zeta t)).re) =
      ∑ i ∈ range n, v i * cosineIntegral l (i + 1) := by
  have h (t : ℝ) : (zeta t * series n v (zeta t)).re =
      ∑ i ∈ range n, v i * Real.cos (((i + 1 : ℕ) : ℝ) * t) := by
    rw [series, mul_sum]
    change Complex.reAddGroupHom (∑ i ∈ range n, _) = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    change (zeta t * ((v i : ℂ) * zeta t ^ i)).re = _
    rw [show zeta t * ((v i : ℂ) * zeta t ^ i) =
        (v i : ℂ) * zeta t ^ (i + 1) by rw [pow_succ]; ring,
      Complex.re_ofReal_mul, zeta_pow, zeta_re]
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum
    (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [intervalIntegral.integral_const_mul, cosineIntegral]

theorem weight_one (t : ℝ) : ‖zeta t + 1‖ ^ 2 = 2 + 2 * Real.cos t := by
  have hn := Complex.sq_norm (zeta t)
  rw [norm_zeta, Complex.normSq_apply] at hn
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, add_zero]
  rw [← zeta_re]
  nlinarith

theorem integral_weight_one :
    (∫ t in (-(Real.pi / 2))..(Real.pi / 2), 1 / ‖zeta t + 1‖ ^ 2) = 1 := by
  have hp := Real.pi_pos
  have hl : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith
  have hcos (t : ℝ) (ht : t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
      0 < Real.cos (t / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hh (t : ℝ) : ‖zeta t + 1‖ ^ 2 = 4 * Real.cos (t / 2) ^ 2 := by
    rw [weight_one, show Real.cos t = Real.cos (2 * (t / 2)) by ring_nf,
      Real.cos_two_mul]
    ring
  have hder (t : ℝ) (ht : t ∈ uIcc (-(Real.pi / 2)) (Real.pi / 2)) :
      HasDerivAt (fun t => Real.tan (t / 2) / 2) (1 / ‖zeta t + 1‖ ^ 2) t := by
    have hc := hcos t (by simpa [uIcc_of_le hl] using ht)
    have hd := ((Real.hasDerivAt_tan hc.ne').comp t ((hasDerivAt_id t).div_const 2)).div_const 2
    convert hd using 1
    · rfl
    · rw [hh]
      ring
  suffices he : IntervalIntegrable (fun t => 1 / ‖zeta t + 1‖ ^ 2) volume
      (-(Real.pi / 2)) (Real.pi / 2) by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder he]
    rw [show (-(Real.pi / 2)) / 2 = -(Real.pi / 4) by ring,
      show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_neg, Real.tan_pi_div_four]
    norm_num
  apply ContinuousOn.intervalIntegrable
  refine continuousOn_const.div (g := fun t => ‖zeta t + 1‖ ^ 2) (Continuous.continuousOn ?_) ?_
  · unfold zeta
    fun_prop
  · intro t ht
    rw [hh]
    rw [uIcc_of_le hl] at ht
    have h := hcos t ht
    positivity


def coeffAt (d : Array (Array ℤ)) (n i : ℕ) : ℤ :=
  if i < n then entry d i else 0

noncomputable def poly (d : Array (Array ℤ)) (n : ℕ) : Polynomial ℤ :=
  ∑ i ∈ range n, monomial i (entry d i)

theorem coeff_poly (d : Array (Array ℤ)) (n i : ℕ) :
    (poly d n).coeff i = coeffAt d n i := by
  rw [poly, finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases h : i < n
  · rw [coeffAt, ite_eq_left h, sum_eq_single_of_mem i (mem_range.mpr h)]
    · simp
    · intro j _ hj
      simp [hj.symm]
  · rw [coeffAt, ite_eq_right h]
    exact sum_eq_zero fun j hj => by
      have hn := mem_range.mp hj
      have hn' : j ≠ i := by omega
      simp [hn'.symm]

def shift (f : ℕ → ℤ) (i : ℕ) : ℤ := if i = 0 then 0 else f (i - 1)

theorem coeff_X_poly (d : Array (Array ℤ)) (n i : ℕ) :
    (X * poly d n).coeff i = shift (coeffAt d n) i := by
  cases i with
  | zero => simp [shift]
  | succ i => simp [shift, coeff_X_mul, coeff_poly]

def checkU (i : ℕ) : ℤ := coeffAt u 221 i -
    (shift (coeffAt a 220) i + coeffAt a 220 i)
def checkB (i : ℕ) : ℤ := coeffAt a 220 i -
    (shift (coeffAt b 219) i + coeffAt b 219 i + if i = 0 then 9009485 else 0)
def checkC (i : ℕ) : ℤ := coeffAt c 440 i -
    (2 * scale * coeffAt a 220 i +
      sumFast (fun j => coeffAt a 220 j * coeffAt u 221 (i - j)) (i+1))

theorem checked (f : ℕ → ℤ) (n : ℕ) (h : sumFast (fun i => |f i|) n = 0)
    {i : ℕ} (hi : i < n) : f i = 0 := by
  rw [sumFast_eq] at h
  have ha : |f i| ≤ ∑ j ∈ range n, |f j| :=
    single_le_sum (fun j _ => abs_nonneg (f j)) (mem_range.mpr hi)
  rw [h, abs_le] at ha
  omega

theorem certificateU : sumFast (fun i => |checkU i|) 221 = 0 := by rfl
theorem certificateB : sumFast (fun i => |checkB i|) 220 = 0 := by rfl

theorem poly_u : poly u 221 = (X + 1) * poly a 220 := by
  ext i
  simp only [add_mul, one_mul, coeff_add, coeff_poly, coeff_X_poly]
  by_cases hi : i < 221
  · exact sub_eq_zero.mp (checked _ _ certificateU hi)
  · have ha : ¬ i < 220 := by omega
    have hb : ¬ i - 1 < 220 := by omega
    simp [coeffAt, shift, hi, ha, hb]

theorem poly_b : poly a 220 = (X + 1) * poly b 219 + C 9009485 := by
  ext i
  simp only [add_mul, one_mul, coeff_add, coeff_poly, coeff_X_poly, coeff_C]
  by_cases hi : i < 220
  · exact sub_eq_zero.mp (checked _ _ certificateB hi)
  · have ha : ¬ i < 219 := by omega
    have hb : ¬ i - 1 < 219 := by omega
    have hi0 : i ≠ 0 := by omega
    simp [coeffAt, shift, hi, hi0, ha, hb]

theorem sumInt_congr {f g : ℕ → ℤ} {n : ℕ}
    (h : ∀ i < n, f i = g i) : sumInt f n = sumInt g n := by
  rw [sumInt_eq, sumInt_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem sumInt_zero (n : ℕ) : sumInt (fun _ => 0) n = 0 := by
  simp [sumInt_eq]

theorem checkCBlock0 : sumInt (fun i => |checkC (16 * 0 + i)|) 16 = 0 := by rfl
theorem checkCBlock1 : sumInt (fun i => |checkC (16 * 1 + i)|) 16 = 0 := by rfl
theorem checkCBlock2 : sumInt (fun i => |checkC (16 * 2 + i)|) 16 = 0 := by rfl
theorem checkCBlock3 : sumInt (fun i => |checkC (16 * 3 + i)|) 16 = 0 := by rfl
theorem checkCBlock4 : sumInt (fun i => |checkC (16 * 4 + i)|) 16 = 0 := by rfl
theorem checkCBlock5 : sumInt (fun i => |checkC (16 * 5 + i)|) 16 = 0 := by rfl
theorem checkCBlock6 : sumInt (fun i => |checkC (16 * 6 + i)|) 16 = 0 := by rfl
theorem checkCBlock7 : sumInt (fun i => |checkC (16 * 7 + i)|) 16 = 0 := by rfl
theorem checkCBlock8 : sumInt (fun i => |checkC (16 * 8 + i)|) 16 = 0 := by rfl
theorem checkCBlock9 : sumInt (fun i => |checkC (16 * 9 + i)|) 16 = 0 := by rfl
theorem checkCBlock10 : sumInt (fun i => |checkC (16 * 10 + i)|) 16 = 0 := by rfl
theorem checkCBlock11 : sumInt (fun i => |checkC (16 * 11 + i)|) 16 = 0 := by rfl
theorem checkCBlock12 : sumInt (fun i => |checkC (16 * 12 + i)|) 16 = 0 := by rfl
theorem checkCBlock13 : sumInt (fun i => |checkC (16 * 13 + i)|) 16 = 0 := by rfl
theorem checkCBlock14 : sumInt (fun i => |checkC (16 * 14 + i)|) 16 = 0 := by rfl
theorem checkCBlock15 : sumInt (fun i => |checkC (16 * 15 + i)|) 16 = 0 := by rfl
theorem checkCBlock16 : sumInt (fun i => |checkC (16 * 16 + i)|) 16 = 0 := by rfl
theorem checkCBlock17 : sumInt (fun i => |checkC (16 * 17 + i)|) 16 = 0 := by rfl
theorem checkCBlock18 : sumInt (fun i => |checkC (16 * 18 + i)|) 16 = 0 := by rfl
theorem checkCBlock19 : sumInt (fun i => |checkC (16 * 19 + i)|) 16 = 0 := by rfl
theorem checkCBlock20 : sumInt (fun i => |checkC (16 * 20 + i)|) 16 = 0 := by rfl
theorem checkCBlock21 : sumInt (fun i => |checkC (16 * 21 + i)|) 16 = 0 := by rfl
theorem checkCBlock22 : sumInt (fun i => |checkC (16 * 22 + i)|) 16 = 0 := by rfl
theorem checkCBlock23 : sumInt (fun i => |checkC (16 * 23 + i)|) 16 = 0 := by rfl
theorem checkCBlock24 : sumInt (fun i => |checkC (16 * 24 + i)|) 16 = 0 := by rfl
theorem checkCBlock25 : sumInt (fun i => |checkC (16 * 25 + i)|) 16 = 0 := by rfl
theorem checkCBlock26 : sumInt (fun i => |checkC (16 * 26 + i)|) 16 = 0 := by rfl

theorem checkCBlocks (j : ℕ) (hj : j < 27) :
    sumInt (fun i => |checkC (16 * j + i)|) 16 = 0 := by
  interval_cases j
  · exact checkCBlock0
  · exact checkCBlock1
  · exact checkCBlock2
  · exact checkCBlock3
  · exact checkCBlock4
  · exact checkCBlock5
  · exact checkCBlock6
  · exact checkCBlock7
  · exact checkCBlock8
  · exact checkCBlock9
  · exact checkCBlock10
  · exact checkCBlock11
  · exact checkCBlock12
  · exact checkCBlock13
  · exact checkCBlock14
  · exact checkCBlock15
  · exact checkCBlock16
  · exact checkCBlock17
  · exact checkCBlock18
  · exact checkCBlock19
  · exact checkCBlock20
  · exact checkCBlock21
  · exact checkCBlock22
  · exact checkCBlock23
  · exact checkCBlock24
  · exact checkCBlock25
  · exact checkCBlock26

theorem certificateC : sumFast (fun i => |checkC i|) 440 = 0 := by
  unfold sumFast
  have h : sumInt (fun j => sumInt (fun i => |checkC (16 * j + i)|) 16) (440 / 16) = 0 :=
    (sumInt_congr checkCBlocks).trans (sumInt_zero _)
  rw [h]
  rfl

def rowC (j : ℕ) : ℤ :=
  sumFast (fun i => entry c i * entry c j * moment (j - i)) j

def energyBlocks : Array ℤ := #[306863616845492547504598734269443503446,
  -2507054404868814544006740142825528719,
  -2239717079695263295809131138381353778,
  -1728737060639854592189829186704474470,
  -1368177698748425985449883112706663584,
  -1119875753324459757257322734365898158,
  -944337660233033627905034686424496448,
  -816955108018117179334696246519337413,
  -722978798253005236168986488089709370,
  -653631120647628722153768941236580223,
  -604126703860035625598124721202769252,
  -573332205600681004896255406305732763,
  -567023137365774648515262815732666362,
  -451769781087671266594345772532996658,
  -14346407327370366764569112727012495,
  -15152316665235873267967129120502445,
  -12949744751222160444238817397831463,
  -10756678917038561508114457002033605,
  -8829994147166388393345331477812392,
  -7178698067228015782430352556042594,
  -5769015957742157662324734501246995,
  -4562401103297234516780849586416325,
  -3524026050863639764166755613860938,
  -2624215568950487173867709405381971,
  -1838066053877417846271557933487064,
  -1144811671574974040423982372065418,
  -529000250880066134904947450407409]

theorem energyCBlock0 : sumInt (fun i => rowC (16 * 0 + i)) 16 = energyBlocks[0]?.getD 0 := by rfl
theorem energyCBlock1 : sumInt (fun i => rowC (16 * 1 + i)) 16 = energyBlocks[1]?.getD 0 := by rfl
theorem energyCBlock2 : sumInt (fun i => rowC (16 * 2 + i)) 16 = energyBlocks[2]?.getD 0 := by rfl
theorem energyCBlock3 : sumInt (fun i => rowC (16 * 3 + i)) 16 = energyBlocks[3]?.getD 0 := by rfl
theorem energyCBlock4 : sumInt (fun i => rowC (16 * 4 + i)) 16 = energyBlocks[4]?.getD 0 := by rfl
theorem energyCBlock5 : sumInt (fun i => rowC (16 * 5 + i)) 16 = energyBlocks[5]?.getD 0 := by rfl
theorem energyCBlock6 : sumInt (fun i => rowC (16 * 6 + i)) 16 = energyBlocks[6]?.getD 0 := by rfl
theorem energyCBlock7 : sumInt (fun i => rowC (16 * 7 + i)) 16 = energyBlocks[7]?.getD 0 := by rfl
theorem energyCBlock8 : sumInt (fun i => rowC (16 * 8 + i)) 16 = energyBlocks[8]?.getD 0 := by rfl
theorem energyCBlock9 : sumInt (fun i => rowC (16 * 9 + i)) 16 = energyBlocks[9]?.getD 0 := by rfl
theorem energyCBlock10 : sumInt (fun i => rowC (16 * 10 + i)) 16 = energyBlocks[10]?.getD 0 := by rfl
theorem energyCBlock11 : sumInt (fun i => rowC (16 * 11 + i)) 16 = energyBlocks[11]?.getD 0 := by rfl
theorem energyCBlock12 : sumInt (fun i => rowC (16 * 12 + i)) 16 = energyBlocks[12]?.getD 0 := by rfl
theorem energyCBlock13 : sumInt (fun i => rowC (16 * 13 + i)) 16 = energyBlocks[13]?.getD 0 := by rfl
theorem energyCBlock14 : sumInt (fun i => rowC (16 * 14 + i)) 16 = energyBlocks[14]?.getD 0 := by rfl
theorem energyCBlock15 : sumInt (fun i => rowC (16 * 15 + i)) 16 = energyBlocks[15]?.getD 0 := by rfl
theorem energyCBlock16 : sumInt (fun i => rowC (16 * 16 + i)) 16 = energyBlocks[16]?.getD 0 := by rfl
theorem energyCBlock17 : sumInt (fun i => rowC (16 * 17 + i)) 16 = energyBlocks[17]?.getD 0 := by rfl
theorem energyCBlock18 : sumInt (fun i => rowC (16 * 18 + i)) 16 = energyBlocks[18]?.getD 0 := by rfl
theorem energyCBlock19 : sumInt (fun i => rowC (16 * 19 + i)) 16 = energyBlocks[19]?.getD 0 := by rfl
theorem energyCBlock20 : sumInt (fun i => rowC (16 * 20 + i)) 16 = energyBlocks[20]?.getD 0 := by rfl
theorem energyCBlock21 : sumInt (fun i => rowC (16 * 21 + i)) 16 = energyBlocks[21]?.getD 0 := by rfl
theorem sumInt_split (f : ℕ → ℤ) (m k : ℕ) : sumInt f (m + k) =
    sumInt f m + sumInt (fun i => f (m + i)) k := by
  induction k with
  | zero => simp [sumInt]
  | succ k ih =>
    rw [Nat.add_succ, sumInt, ih, sumInt, add_assoc]

theorem energyCBlock22Left : sumInt (fun i => rowC (16 * 22 + i)) 8 = -1882512973729308241770915637441066 := by rfl
theorem energyCBlock22Right : sumInt (fun i => rowC (16 * 22 + (8 + i))) 8 = -1641513077134331522395839976419872 := by rfl
theorem energyCBlock22 : sumInt (fun i => rowC (16 * 22 + i)) 16 = energyBlocks[22]?.getD 0 := by
  rw [show 16 = 8 + 8 by decide, sumInt_split, energyCBlock22Left, energyCBlock22Right]
  rfl
theorem energyCBlock23Left : sumInt (fun i => rowC (16 * 23 + i)) 8 = -1416947522498693855861248752718813 := by rfl
theorem energyCBlock23Right : sumInt (fun i => rowC (16 * 23 + (8 + i))) 8 = -1207268046451793318006460652663158 := by rfl
theorem energyCBlock23 : sumInt (fun i => rowC (16 * 23 + i)) 16 = energyBlocks[23]?.getD 0 := by
  rw [show 16 = 8 + 8 by decide, sumInt_split, energyCBlock23Left, energyCBlock23Right]
  rfl
theorem energyCBlock24Left : sumInt (fun i => rowC (16 * 24 + i)) 8 = -1011054970673733008769740317338800 := by rfl
theorem energyCBlock24Right : sumInt (fun i => rowC (16 * 24 + (8 + i))) 8 = -827011083203684837501817616148264 := by rfl
theorem energyCBlock24 : sumInt (fun i => rowC (16 * 24 + i)) 16 = energyBlocks[24]?.getD 0 := by
  rw [show 16 = 8 + 8 by decide, sumInt_split, energyCBlock24Left, energyCBlock24Right]
  rfl
theorem energyCBlock25Left : sumInt (fun i => rowC (16 * 25 + i)) 8 = -653956217297036835909210665449571 := by rfl
theorem energyCBlock25Right : sumInt (fun i => rowC (16 * 25 + (8 + i))) 8 = -490855454277937204514771706615847 := by rfl
theorem energyCBlock25 : sumInt (fun i => rowC (16 * 25 + i)) 16 = energyBlocks[25]?.getD 0 := by
  rw [show 16 = 8 + 8 by decide, sumInt_split, energyCBlock25Left, energyCBlock25Right]
  rfl
theorem energyCBlock26Left : sumInt (fun i => rowC (16 * 26 + i)) 8 = -336919590002912553402941943092294 := by rfl
theorem energyCBlock26Right : sumInt (fun i => rowC (16 * 26 + (8 + i))) 8 = -192080660877153581502005507315115 := by rfl
theorem energyCBlock26 : sumInt (fun i => rowC (16 * 26 + i)) 16 = energyBlocks[26]?.getD 0 := by
  rw [show 16 = 8 + 8 by decide, sumInt_split, energyCBlock26Left, energyCBlock26Right]
  rfl

theorem energyBlocks_eq (j : ℕ) (hj : j < 27) :
    sumInt (fun i => rowC (16 * j + i)) 16 = energyBlocks[j]?.getD 0 := by
  interval_cases j
  · exact energyCBlock0
  · exact energyCBlock1
  · exact energyCBlock2
  · exact energyCBlock3
  · exact energyCBlock4
  · exact energyCBlock5
  · exact energyCBlock6
  · exact energyCBlock7
  · exact energyCBlock8
  · exact energyCBlock9
  · exact energyCBlock10
  · exact energyCBlock11
  · exact energyCBlock12
  · exact energyCBlock13
  · exact energyCBlock14
  · exact energyCBlock15
  · exact energyCBlock16
  · exact energyCBlock17
  · exact energyCBlock18
  · exact energyCBlock19
  · exact energyCBlock20
  · exact energyCBlock21
  · exact energyCBlock22
  · exact energyCBlock23
  · exact energyCBlock24
  · exact energyCBlock25
  · exact energyCBlock26

theorem certC : halfEnergy c 440 = 3347690165398104769112791859686269482416 := by
  unfold halfEnergy sumFast
  have h : sumInt (fun j => sumInt (fun i => rowC (16 * j + i)) 16) 27 =
      sumInt (fun j => energyBlocks[j]?.getD 0) 27 :=
    sumInt_congr energyBlocks_eq
  change (sumInt (fun j => sumInt (fun i => rowC (16 * j + i)) 16) 27 +
      sumInt (fun i => rowC (432 + i)) 8) * 2 + squares c 440 * moment 0 = _
  rw [h]
  rfl

theorem certSq : squares a 220 = 187482177410759 := by rfl
theorem certA : halfEnergy a 220 = 66429459989951811181515 := by rfl
theorem certL : halfLinear = 4744637241008771 := by rfl

theorem poly_c_of (h : ∀ i < 440, checkC i = 0) :
    poly c 440 = C (2 * scale) * poly a 220 + poly a 220 * poly u 221 := by
  ext i
  rw [coeff_add, coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_poly]
  by_cases hi : i < 440
  · have hc := h i hi
    unfold checkC at hc
    rw [sumFast_eq] at hc
    exact sub_eq_zero.mp hc
  · have ha : ¬ i < 220 := by omega
    simp only [coeffAt, ite_eq_right hi, ite_eq_right ha, mul_zero, zero_add]
    symm
    apply sum_eq_zero
    intro j _
    by_cases hj : j < 220
    · have hn : ¬ i - j < 221 := by omega
      simp [hn]
    · simp [hj]

noncomputable def cp (d : Array (Array ℤ)) (n : ℕ) (s : ℝ) : Polynomial ℂ :=
  C ((s : ℂ)⁻¹) * (poly d n).map (Int.castRingHom ℂ)

theorem eval_cp (d : Array (Array ℤ)) (n : ℕ) (s : ℝ) (z : ℂ) :
    (cp d n s).eval z = series n (fun i => (entry d i : ℝ) / s) z := by
  simp only [cp, poly, Polynomial.map_sum, map_monomial, eval_mul, eval_C, eval_finsetSum,
    eval_monomial, series, Int.coe_castRingHom, mul_sum, Complex.ofReal_div, Complex.ofReal_intCast]
  apply sum_congr rfl
  intro i _
  ring


theorem poly_c : poly c 440 = C (2 * scale) * poly a 220 + poly a 220 * poly u 221 :=
  poly_c_of fun _ hi => checked _ _ certificateC hi

noncomputable def coeffR (d : Array (Array ℤ)) (s : ℝ) (i : ℕ) := (entry d i : ℝ) / s

theorem totalAbs_cast (d : Array (Array ℤ)) (n : ℕ) (s : ℝ) (hs : 0 < s) :
    (∑ i ∈ range n, |coeffR d s i|) = (totalAbs d n : ℝ) / s := by
  simp [coeffR, totalAbs, sumFast_eq, abs_div, abs_of_pos hs, sum_div]

theorem squares_cast (d : Array (Array ℤ)) (n : ℕ) (s : ℝ) :
    (∑ i ∈ range n, coeffR d s i ^ 2) = (squares d n : ℝ) / s ^ 2 := by
  simp [coeffR, squares, sumFast_eq, div_pow, sum_div]

noncomputable def momentR (n : ℕ) := (moment n : ℝ) / 100000000

theorem halfEnergy_cast (d : Array (Array ℤ)) (n : ℕ) (s : ℝ) :
    (halfEnergy d n : ℝ) / (s ^ 2 * 100000000) =
      momentR 0 * (∑ j ∈ range n, coeffR d s j ^ 2) +
      2 * ∑ j ∈ range n, ∑ i ∈ range j,
        coeffR d s i * coeffR d s j * momentR (j - i) := by
  simp only [halfEnergy, squares, sumFast_eq, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_sum, Int.cast_pow, coeffR, momentR, div_pow]
  have hh (i j : ℕ) :
      (entry d i : ℝ) / s * ((entry d j : ℝ) / s) * ((moment (j - i) : ℝ) / 100000000) =
      ((entry d i : ℝ) * (entry d j : ℝ) * (moment (j - i) : ℝ)) / (s ^ 2 * 100000000) := by ring
  simp_rw [hh, ← sum_div]
  ring

theorem abs_sum_bound {f g : ℕ → ℝ} {n : ℕ}
    (h : ∀ i < n, |f i| ≤ g i) : |∑ i ∈ range n, f i| ≤ ∑ i ∈ range n, g i :=
  (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h i (mem_range.mp hi))

theorem half_error (d : Array (Array ℤ)) (n : ℕ) (s : ℝ) (hs : 0 < s) (L : ℝ)
    (hL : (totalAbs d n : ℝ) / s ≤ L) :
    |(∫ t in (-(Real.pi / 2))..(Real.pi / 2), ‖series n (coeffR d s) (zeta t)‖ ^ 2) -
       (halfEnergy d n : ℝ) / (s ^ 2 * 100000000)| ≤ 3 * L ^ 2 / 100000000 := by
  let v := coeffR d s
  let A := ∑ i ∈ range n, |v i|
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  have hA : A ≤ L := (totalAbs_cast _ _ _ hs).trans_le hL
  let e := fun k => cosineIntegral (Real.pi / 2) k - momentR k
  have he k : |e k| ≤ 1 / 100000000 := moment_error k
  have h0 : |Real.pi - momentR 0| ≤ 1 / 100000000 := by
    simpa [e, cosineIntegral, integral_cos_nat, momentR,
      show 2 * (Real.pi / 2) = Real.pi by ring] using he 0
  rw [integral_energy, halfEnergy_cast _ _ _]
  change |2 * (Real.pi / 2) * (∑ j ∈ range n, v j ^ 2) +
      2 * (∑ j ∈ range n, ∑ i ∈ range j, v i * v j * cosineIntegral (Real.pi / 2) (j - i)) -
      (momentR 0 * (∑ j ∈ range n, v j ^ 2) +
      2 * ∑ j ∈ range n, ∑ i ∈ range j, v i * v j * momentR (j - i))| ≤ _
  have hdiff : (∑ j ∈ range n, ∑ i ∈ range j, v i * v j * cosineIntegral (Real.pi / 2) (j - i)) -
      (∑ j ∈ range n, ∑ i ∈ range j, v i * v j * momentR (j - i)) =
       ∑ j ∈ range n, ∑ i ∈ range j, v i * v j * e (j - i) := by
    simp_rw [e, mul_sub, sum_sub_distrib]
  rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
  rw [show Real.pi * (∑ j ∈ range n, v j ^ 2) +
      2 * (∑ j ∈ range n, ∑ i ∈ range j, v i * v j * cosineIntegral (Real.pi / 2) (j - i)) -
      (momentR 0 * (∑ j ∈ range n, v j ^ 2) +
      2 * ∑ j ∈ range n, ∑ i ∈ range j, v i * v j * momentR (j - i)) =
      (Real.pi - momentR 0) * (∑ j ∈ range n, v j ^ 2) +
      2 * ((∑ j ∈ range n, ∑ i ∈ range j, v i * v j * cosineIntegral (Real.pi / 2) (j - i)) -
      (∑ j ∈ range n, ∑ i ∈ range j, v i * v j * momentR (j - i))) by ring, hdiff]
  have hsq : (∑ j ∈ range n, v j ^ 2) ≤ A ^ 2 := by
    calc
      _ = ∑ j ∈ range n, |v j| * |v j| := by simp [← pow_two, sq_abs]
      _ ≤ ∑ j ∈ range n, A * |v j| := sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (single_le_sum (fun i _ => abs_nonneg (v i)) hj) (abs_nonneg _)
      _ = A ^ 2 := by rw [← mul_sum]; ring
  have hoff : |∑ j ∈ range n, ∑ i ∈ range j, v i * v j * e (j - i)| ≤
      A ^ 2 / 100000000 := by
    calc
      _ ≤ ∑ j ∈ range n, (A * |v j| / 100000000) := by
        apply abs_sum_bound
        intro j hj
        have hjn : range j ⊆ range n := range_mono hj.le
        calc
          _ ≤ ∑ i ∈ range j, |v i| * |v j| / 100000000 := by
            apply abs_sum_bound
            intro i _
            rw [abs_mul, abs_mul, div_eq_mul_inv]
            simp only [← one_div]
            exact mul_le_mul_of_nonneg_left (he _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ ≤ ∑ i ∈ range n, |v i| * |v j| / 100000000 :=
            sum_le_sum_of_subset_of_nonneg hjn (fun i _ _ => by positivity)
          _ = _ := by rw [← sum_div, ← sum_mul]
      _ = _ := by rw [← sum_div, ← mul_sum]; ring
  have hed := abs_add_le ((Real.pi - momentR 0) * (∑ j ∈ range n, v j ^ 2))
    (2 * ∑ j ∈ range n, ∑ i ∈ range j, v i * v j * e (j - i))
  refine hed.trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num),
    abs_of_nonneg (sum_nonneg fun i _ => sq_nonneg (v i))]
  have hx := mul_le_mul h0 hsq (sum_nonneg fun i _ => sq_nonneg (v i)) (by norm_num)
  have hy : A ^ 2 ≤ L ^ 2 := by nlinarith
  linarith

theorem half_linear_error :
    |(2 * (∫ t in (-(Real.pi / 2))..(Real.pi / 2),
      (zeta t * series 219 (coeffR b 100000000) (zeta t)).re) +
        (9009485 / 100000000) * Real.pi) -
      (halfLinear : ℝ) / 10000000000000000| ≤ 1 / 100000000 := by
  rw [integral_real_series]
  let v := coeffR b 100000000
  let e := fun k => cosineIntegral (Real.pi / 2) k - momentR k
  have he k : |e k| ≤ 1 / 100000000 := moment_error k
  have h0 : |Real.pi - momentR 0| ≤ 1 / 100000000 := by
    simpa [e, cosineIntegral, integral_cos_nat, momentR,
      show 2 * (Real.pi / 2) = Real.pi by ring] using he 0
  have hcast :
      (halfLinear : ℝ) / 10000000000000000 =
        2 * (∑ i ∈ range 219, v i * momentR (i+1)) + (9009485 / 100000000) * momentR 0 := by
    simp only [halfLinear, sumFast_eq, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum,
      v, coeffR, momentR]
    simp_rw [show ∀ i : ℕ, ((entry b i : ℝ) / 100000000) *
        ((moment (i + 1) : ℝ) / 100000000) =
        (entry b i : ℝ) * (moment (i + 1) : ℝ) / 10000000000000000 by intro; ring, ← sum_div]
    ring
  rw [hcast]
  change |2 * (∑ i ∈ range 219, v i * cosineIntegral (Real.pi / 2) (i + 1)) +
    (9009485 / 100000000) * Real.pi -
    (2 * (∑ i ∈ range 219, v i * momentR (i + 1)) + (9009485 / 100000000) * momentR 0)| ≤ _
  have hdiff : (∑ i ∈ range 219, v i * cosineIntegral (Real.pi / 2) (i + 1)) -
      (∑ i ∈ range 219, v i * momentR (i + 1)) =
      ∑ i ∈ range 219, v i * e (i + 1) := by simp_rw [e, mul_sub, sum_sub_distrib]
  rw [show 2 * (∑ i ∈ range 219, v i * cosineIntegral (Real.pi / 2) (i + 1)) +
      (9009485 / 100000000) * Real.pi -
      (2 * (∑ i ∈ range 219, v i * momentR (i + 1)) + (9009485 / 100000000) * momentR 0) =
      2 * ((∑ i ∈ range 219, v i * cosineIntegral (Real.pi / 2) (i + 1)) -
      (∑ i ∈ range 219, v i * momentR (i + 1))) +
      (9009485 / 100000000) * (Real.pi - momentR 0) by ring, hdiff]
  have hnorm : (∑ i ∈ range 219, |v i|) ≤ 26 / 100 := by
    rw [totalAbs_cast _ _ _ (by norm_num)]
    have h : (totalAbs b 219 : ℝ) ≤ 26000000 := by exact_mod_cast abs_b
    linarith
  have he' : |∑ i ∈ range 219, v i * e (i + 1)| ≤ (26 / 100) / 100000000 := by
    calc
      _ ≤ ∑ i ∈ range 219, |v i| / 100000000 := by
        apply abs_sum_bound
        intro i _
        rw [abs_mul, div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left (he _) (abs_nonneg _)
      _ ≤ _ := by rw [← sum_div]; gcongr
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  norm_num
  linarith


noncomputable def rho : ℝ := 999999 / 1000000
noncomputable def p := cp a 220 100000000
noncomputable def W (r : ℝ) : Polynomial ℂ := (X + C (r : ℂ)) * p
noncomputable def w (r : ℝ) (t : ℝ) := (W r).eval (zeta t)
noncomputable def q (r : ℝ) (t : ℝ) := p.eval (zeta t) * (2 + w r t)
noncomputable def D (r : ℝ) (t : ℝ) := ‖zeta t + (r : ℂ)‖ ^ 2
noncomputable def E (t : ℝ) := ‖p.eval (zeta t)‖ ^ 2
noncomputable def linear (r : ℝ) (t : ℝ) := 2 * (w r t).re / D r t
noncomputable def central (r : ℝ) (t : ℝ) := ‖q r t‖ ^ 2 / 2 + (639 / 2500) / D r t - linear r t
noncomputable def f : Polynomial ℂ := W rho * (C 2 + W rho)
noncomputable def g (x : ℂ) := min (‖1 + x‖ - 1) (((639 : ℝ) / 1250 + ‖x‖ ^ 2) / 2)
noncomputable def integrand (t : ℝ) := g (f.eval (zeta t)) / D rho t

theorem eval_w (r t : ℝ) :
    w r t = (zeta t + (r : ℂ)) * p.eval (zeta t) := by simp [w, W]

theorem w_one (t : ℝ) :
    w 1 t = (cp u 221 100000000).eval (zeta t) := by
  rw [eval_w, cp, p, cp, poly_u]
  simp only [Polynomial.map_mul, Polynomial.map_add, map_X, Polynomial.map_one, eval_mul,
    eval_add, eval_X, eval_C, eval_one, Complex.ofReal_one]
  ring

theorem q_one (t : ℝ) :
    q 1 t = (cp c 440 10000000000000000).eval (zeta t) := by
  rw [q, w_one, p, cp, cp, cp, poly_c]
  simp [scale]
  ring

theorem p_division (z : ℂ) :
    p.eval z = (z + 1) * (cp b 219 100000000).eval z + (9009485 / 100000000 : ℂ) := by
  rw [p, cp, cp, poly_b]
  simp
  ring

theorem p_bound (t : ℝ) : ‖p.eval (zeta t)‖ ≤ 2 / 5 := by
  rw [p, eval_cp]
  apply (norm_series _ _ (norm_zeta t)).trans
  change (∑ i ∈ range 220, |coeffR a 100000000 i|) ≤ 2 / 5
  rw [totalAbs_cast _ _ _ (by norm_num)]
  have h : (totalAbs a 220 : ℝ) ≤ 40000000 := by exact_mod_cast abs_a
  linarith

theorem w_one_bound (t : ℝ) : ‖w 1 t‖ ≤ 67 / 100 := by
  rw [w_one, eval_cp]
  apply (norm_series _ _ (norm_zeta t)).trans
  change (∑ i ∈ range 221, |coeffR u 100000000 i|) ≤ 67 / 100
  rw [totalAbs_cast _ _ _ (by norm_num)]
  have h : (totalAbs u 221 : ℝ) ≤ 67000000 := by exact_mod_cast abs_u
  linarith

theorem w_diff (t : ℝ) : ‖w rho t - w 1 t‖ ≤ 1 / 1000000 * (2 / 5) := by
  rw [eval_w, eval_w, ← sub_mul, add_sub_add_left_eq_sub, ← Complex.ofReal_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have he : |rho - 1| = (1 : ℝ) / 1000000 := by norm_num [rho]
  rw [he]
  gcongr
  exact p_bound t

theorem w_bound (r t : ℝ) (hr : r = rho ∨ r = 1) : ‖w r t‖ ≤ 68 / 100 := by
  rcases hr with rfl | rfl
  · have h := norm_add_le (w rho t - w 1 t) (w 1 t)
    rw [sub_add_cancel] at h
    linarith [w_diff t, w_one_bound t]
  · linarith [w_one_bound t]

theorem q_bound (r t : ℝ) (hr : r = rho ∨ r = 1) : ‖q r t‖ ≤ 11 / 10 := by
  rw [q, norm_mul]
  have h : ‖(2 : ℂ) + w r t‖ ≤ 268 / 100 := by
    have hh := norm_add_le (2 : ℂ) (w r t)
    have hn : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith [w_bound r t hr]
  calc
    _ ≤ (2 / 5) * (268 / 100) :=
      mul_le_mul (p_bound t) h (norm_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

theorem q_diff (t : ℝ) : ‖q rho t - q 1 t‖ ≤ 1 / 1000000 * (2 / 5) ^ 2 := by
  rw [q, q, ← mul_sub, add_sub_add_left_eq_sub, norm_mul]
  have h := mul_le_mul (p_bound t) (w_diff t) (norm_nonneg _) (by norm_num)
  linarith

theorem q_sq_diff (t : ℝ) : ‖q rho t‖ ^ 2 / 2 ≤ ‖q 1 t‖ ^ 2 / 2 + 1 / 1000000 := by
  have h := norm_add_le (q rho t - q 1 t) (q 1 t)
  rw [sub_add_cancel] at h
  have hsum : ‖q rho t‖ + ‖q 1 t‖ ≤ 2 * (11 / 10) := by
    linarith [q_bound rho t (Or.inl rfl), q_bound 1 t (Or.inr rfl)]
  have hd' : ‖q rho t‖ - ‖q 1 t‖ ≤ 1 / 1000000 * (2 / 5) ^ 2 := by linarith [q_diff t]
  have hh := mul_le_mul hd' hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
  nlinarith

theorem D_formula (r t : ℝ) : D r t = 1 + 2 * r * Real.cos t + r ^ 2 := by
  have hn := Complex.sq_norm (zeta t)
  rw [norm_zeta, Complex.normSq_apply] at hn
  rw [D, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, add_zero, ← zeta_re]
  nlinarith

theorem zeta_add_rho_ne (t : ℝ) : zeta t + (rho : ℂ) ≠ 0 := by
  intro h
  have h' : zeta t = -(rho : ℂ) := eq_neg_of_add_eq_zero_left h
  have hn := norm_zeta t
  rw [h', norm_neg, Complex.norm_real, Real.norm_eq_abs] at hn
  norm_num [rho] at hn

theorem D_pos (t : ℝ) : 0 < D rho t := by
  exact pow_pos (norm_pos_iff.mpr (zeta_add_rho_ne t)) _

theorem D_arc (r t : ℝ) (hr : r = rho ∨ r = 1) (ht : 0 ≤ Real.cos t) :
    1 ≤ ‖zeta t + (r : ℂ)‖ := by
  have h : 0 ≤ r := by rcases hr with rfl | rfl <;> norm_num [rho]
  have ha := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) h) ht
  have hd := D_formula r t
  unfold D at hd
  nlinarith [norm_nonneg (zeta t + (r : ℂ)), sq_nonneg r]

theorem weight_diff (t : ℝ) (ht : 0 ≤ Real.cos t) :
    (639 / 2500 : ℝ) / D rho t ≤ (639 / 2500 : ℝ) / D 1 t + 2 / 1000000 := by
  have h1 : 1 ≤ D 1 t := by
    unfold D
    nlinarith [D_arc 1 t (Or.inr rfl) ht]
  have hr : 1 ≤ D rho t := by
    unfold D
    nlinarith [D_arc rho t (Or.inl rfl) ht]
  have hdiff : D 1 t - D rho t ≤ 4 / 1000000 := by
    rw [D_formula, D_formula]
    norm_num [rho]
    linarith [Real.cos_le_one t]
  have hprod : 1 ≤ D rho t * D 1 t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h1)]
  have hden : 0 < D rho t * D 1 t := by positivity
  have hh : (639 / 2500 : ℝ) * (D 1 t - D rho t) ≤ 2 / 1000000 * (D rho t * D 1 t) := by
    linarith
  have h := (div_le_iff₀ hden).2 hh
  have he : (639 / 2500 : ℝ) / D rho t - (639 / 2500 : ℝ) / D 1 t =
    ((639 / 2500 : ℝ) * (D 1 t - D rho t)) / (D rho t * D 1 t) := by
    field_simp
  linarith


theorem linear_diff (t : ℝ) (ht : 0 ≤ Real.cos t) :
    linear 1 t ≤ linear rho t + 7 / 1000000 := by
  have h1 : 1 ≤ D 1 t := by
    unfold D
    nlinarith [D_arc 1 t (Or.inr rfl) ht]
  have hr : 1 ≤ D rho t := by
    unfold D
    nlinarith [D_arc rho t (Or.inl rfl) ht]
  have hdiff : |D rho t - D 1 t| ≤ 4 / 1000000 := by
    rw [abs_le, D_formula, D_formula]
    norm_num [rho]
    constructor <;> linarith [Real.cos_le_one t]
  have hprod : 1 ≤ D rho t * D 1 t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h1)]
  have hd : (w 1 t).re - (w rho t).re ≤ 1 / 1000000 * (2 / 5) := by
    have h := Complex.abs_re_le_norm (w rho t - w 1 t)
    rw [Complex.sub_re] at h
    have h' := (neg_le_abs ((w rho t).re - (w 1 t).re)).trans (h.trans (w_diff t))
    linarith
  have ha : |(w 1 t).re| ≤ 67 / 100 :=
    (Complex.abs_re_le_norm _).trans (w_one_bound t)
  have hx : 2 * ((w 1 t).re - (w rho t).re) / D rho t ≤ 8 / 10000000 := by
    apply (div_le_iff₀ (D_pos t)).2
    linarith
  have hy : 2 * (w 1 t).re * (D rho t - D 1 t) / (D rho t * D 1 t) ≤ 6 / 1000000 := by
    apply (div_le_iff₀ (show 0 < D rho t * D 1 t by linarith)).2
    have h := mul_le_mul ha hdiff (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h
    linarith [le_abs_self ((w 1 t).re * (D rho t - D 1 t))]
  have he : linear 1 t - linear rho t =
      2 * ((w 1 t).re - (w rho t).re) / D rho t +
      2 * (w 1 t).re * (D rho t - D 1 t) / (D rho t * D 1 t) := by
    have h1' : D 1 t ≠ 0 := by linarith
    unfold linear
    field_simp [(D_pos t).ne', h1']
    ring
  linarith

theorem central_diff (t : ℝ) (ht : 0 ≤ Real.cos t) :
    central rho t ≤ central 1 t + 10 / 1000000 := by
  unfold central
  linarith [q_sq_diff t, weight_diff t ht, linear_diff t ht]

theorem linear_one (t : ℝ) (ht : 0 ≤ Real.cos t) :
    linear 1 t = 2 * (zeta t * (cp b 219 100000000).eval (zeta t)).re + 9009485 / 100000000 := by
  let z := zeta t
  let B := (cp b 219 100000000).eval z
  have hz : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj', norm_zeta]
    norm_num
  have hD : (D 1 t : ℂ) * z = (z + 1) ^ 2 := by
    change ((‖z + 1‖ ^ 2 : ℝ) : ℂ) * z = _
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_add, map_one]
    calc
      _ = (z + 1) * (z * (starRingEnd ℂ) z + z) := by ring
      _ = _ := by rw [hz]; ring
  have h_re : (z + 1).re = D 1 t / 2 := by
    rw [D_formula, Complex.add_re, Complex.one_re]
    change (zeta t).re + 1 = _
    rw [zeta_re]
    ring
  have hw : w 1 t = (D 1 t : ℂ) * (z * B) + (9009485 / 100000000 : ℂ) * (z + 1) := by
    rw [eval_w, p_division]
    simp only [Complex.ofReal_one]
    change (z + 1) * ((z + 1) * B + 9009485 / 100000000) = _
    calc
      _ = (z + 1) ^ 2 * B + 9009485 / 100000000 * (z + 1) := by ring
      _ = _ := by rw [← mul_assoc, hD]
  have hwre : (w 1 t).re = D 1 t * (z * B).re +
      (9009485 / 100000000 : ℝ) * (D 1 t / 2) := by
    rw [hw, Complex.add_re, Complex.re_ofReal_mul,
      show (9009485 / 100000000 : ℂ) = ((9009485 / 100000000 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, h_re]
  have hpos : 0 < D 1 t := by
    unfold D
    nlinarith [D_arc 1 t (Or.inr rfl) ht]
  unfold linear
  rw [hwre]
  field_simp [hpos.ne']
  ring

theorem continuous_zeta : Continuous zeta := by unfold zeta; fun_prop
theorem continuous_w (r : ℝ) : Continuous (w r) :=
  (W r).differentiable.continuous.comp continuous_zeta
theorem continuous_q (r : ℝ) : Continuous (q r) :=
  (p.differentiable.continuous.comp continuous_zeta).mul (continuous_const.add (continuous_w r))
theorem continuous_D (r : ℝ) : Continuous (D r) :=
  ((continuous_zeta.add continuous_const).norm).pow 2
theorem continuous_E : Continuous E :=
  ((p.differentiable.continuous.comp continuous_zeta).norm).pow 2
theorem continuous_linear : Continuous (linear rho) :=
  (continuous_const.mul (Complex.continuous_re.comp (continuous_w rho))).div
    (continuous_D rho) fun t => (D_pos t).ne'
theorem continuous_central : Continuous (central rho) := by
  refine (((continuous_q rho).norm.pow 2).div_const 2).add ?_ |>.sub continuous_linear
  exact continuous_const.div (continuous_D rho) fun t => (D_pos t).ne'
theorem continuous_integrand : Continuous integrand := by
  unfold integrand g
  have h := f.differentiable.continuous.comp continuous_zeta
  exact (((continuous_const.add h).norm.sub continuous_const).min
    ((continuous_const.add (h.norm.pow 2)).div_const 2)).div (continuous_D rho)
    fun t => (D_pos t).ne'

theorem f_eval (t : ℝ) : f.eval (zeta t) = w rho t * (2 + w rho t) := by simp [f, w]

theorem f_eval_root : f.eval (-(rho : ℂ)) = 0 := by simp [f, W]

theorem f_unit (t : ℝ) : ‖f.eval (zeta t)‖ ≤ 2 ∧ 1 / 10 ≤ ‖1 + f.eval (zeta t)‖ := by
  rw [f_eval]
  have hw := w_bound rho t (Or.inl rfl)
  have h2 : ‖(2 : ℂ) + w rho t‖ ≤ 268 / 100 := by
    have hh := norm_add_le (2 : ℂ) (w rho t)
    have hn : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith
  constructor
  · rw [norm_mul]
    have h := mul_le_mul hw h2 (norm_nonneg _) (by norm_num)
    linarith
  · rw [show (1 : ℂ) + w rho t * (2 + w rho t) = (1 + w rho t) ^ 2 by ring, norm_pow]
    have h := norm_add_le ((1 : ℂ) + w rho t) (-w rho t)
    rw [add_neg_cancel_right, norm_one, norm_neg] at h
    nlinarith [sq_nonneg (‖1 + w rho t‖ - 32 / 100)]

-- Use the first entry of the minimum on the two outer arcs and the second on the central arc.
theorem bound_outside (t : ℝ) : integrand t ≤ linear rho t + E t := by
  have hd := D_pos t
  unfold integrand g
  apply (div_le_div_of_nonneg_right (min_le_left _ _) hd.le).trans
  rw [f_eval, show (1 : ℂ) + w rho t * (2 + w rho t) = (1 + w rho t) ^ 2 by ring, norm_pow]
  have h : ‖1 + w rho t‖ ^ 2 - 1 = 2 * (w rho t).re + ‖w rho t‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, zero_add]
    ring
  rw [h, add_div]
  unfold linear E
  rw [eval_w, norm_mul, mul_pow, ← D, mul_div_cancel_left₀ _ hd.ne']

theorem bound_inside (t : ℝ) : integrand t ≤ linear rho t + central rho t := by
  have hd := D_pos t
  unfold integrand g
  apply (div_le_div_of_nonneg_right (min_le_right _ _) hd.le).trans
  have h : f.eval (zeta t) = (zeta t + (rho : ℂ)) * q rho t := by
    rw [f_eval, q, eval_w, mul_assoc]
  rw [h, norm_mul, mul_pow, ← D]
  unfold central
  field_simp [hd.ne']
  ring_nf
  exact le_rfl


theorem cos_arc {t : ℝ} (ht : t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) : 0 ≤ Real.cos t :=
  Real.cos_nonneg_of_mem_Icc ht

-- The linear term integrates to zero by the Poisson formula at the root of W.
theorem linear_average_zero : (∫ t in (-Real.pi)..Real.pi, linear rho t) = 0 := by
  have hf : DiffContOnCl ℂ ((W rho).eval) (Metric.ball (0 : ℂ) 1) :=
    (W rho).differentiable.differentiableOn.diffContOnCl
  have hw : -(rho : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    norm_num [rho]
  have h := hf.circleAverage_poissonKernel_smul' hw
  rw [Real.circleAverage_eq_integral_add (-Real.pi)] at h
  rw [intervalIntegral.integral_comp_add_right
    (fun t => ((‖circleMap 0 1 t - 0‖ ^ 2 - ‖-(rho : ℂ) - 0‖ ^ 2) /
      ‖(circleMap 0 1 t - 0) - (-(rho : ℂ) - 0)‖ ^ 2) • (W rho).eval (circleMap 0 1 t))] at h
  have he : circleMap 0 1 = zeta := by
    funext t
    simp [circleMap, zeta]
  rw [he, zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring] at h
  have hroot : (W rho).eval (-(rho : ℂ)) = 0 := by simp [W]
  have hn : ‖(rho : ℂ)‖ = rho := by norm_num [rho, Complex.norm_real, Real.norm_eq_abs]
  simp only [sub_zero, norm_neg, hn, norm_zeta, one_pow, sub_neg_eq_add, hroot] at h
  change (2 * Real.pi)⁻¹ • (∫ t in (-Real.pi)..Real.pi,
    ((1 - rho ^ 2) / D rho t) • w rho t) = 0 at h
  have hπ : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  have h0 := (smul_eq_zero.mp h).resolve_left hπ
  have hcont : Continuous (fun t => ((1 - rho ^ 2) / D rho t) • w rho t) :=
    (continuous_const.div (continuous_D rho) fun t => (D_pos t).ne').smul (continuous_w rho)
  have hh := Complex.reCLM.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
  rw [h0, map_zero] at hh
  have hh' : (∫ t in (-Real.pi)..Real.pi, ((1 - rho ^ 2) / 2) * linear rho t) = 0 := by
    convert hh using 1
    apply intervalIntegral.integral_congr
    intro t _
    change ((1 - rho ^ 2) / 2) * (2 * (w rho t).re / D rho t) =
      (((1 - rho ^ 2) / D rho t) • w rho t).re
    rw [Complex.smul_re, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_const_mul] at hh'
  have hρ : (1 - rho ^ 2) / 2 ≠ 0 := by norm_num [rho]
  exact (mul_eq_zero.mp hh').resolve_left hρ

theorem full_bound :
    (∫ t in (-Real.pi)..Real.pi, E t) ≤ 117799 / 1000000 := by
  simp only [E, p, eval_cp]
  rw [full_energy]
  change 2 * Real.pi * (∑ j ∈ range 220, coeffR a 100000000 j ^ 2) ≤ _
  rw [squares_cast, certSq]
  nlinarith [Real.pi_lt_d20]

theorem half_a_bound :
    66429 / 1000000 ≤ ∫ t in (-(Real.pi / 2))..(Real.pi / 2), E t := by
  have hL : (totalAbs a 220 : ℝ) / 100000000 ≤ 2 / 5 := by
    have h : (totalAbs a 220 : ℝ) ≤ 40000000 := by exact_mod_cast abs_a
    linarith
  have h := half_error a 220 100000000 (by norm_num) (2 / 5) hL
  rw [certA, abs_le] at h
  simp only [E, p, eval_cp]
  change _ ≤ ∫ t in (-(Real.pi / 2))..(Real.pi / 2),
    ‖series 220 (coeffR a 100000000) (zeta t)‖ ^ 2
  linarith [h.1]

theorem half_c_bound :
    (∫ t in (-(Real.pi / 2))..(Real.pi / 2), ‖q 1 t‖ ^ 2) ≤ 334770 / 1000000 := by
  have hL : (totalAbs c 440 : ℝ) / 10000000000000000 ≤ 1 := by
    have h : (totalAbs c 440 : ℝ) ≤ 10000000000000000 := by exact_mod_cast abs_c
    linarith
  have h := half_error c 440 10000000000000000 (by norm_num) 1 hL
  rw [certC, abs_le] at h
  simp only [q_one, eval_cp]
  change (∫ t in (-(Real.pi / 2))..(Real.pi / 2),
    ‖series 440 (coeffR c 10000000000000000) (zeta t)‖ ^ 2) ≤ _
  linarith [h.2]

theorem central_bound :
    (∫ t in (-(Real.pi / 2))..(Real.pi / 2), central rho t) ≤
      (334770 / 1000000 : ℝ) / 2 + 639 / 2500 - 474463 / 1000000 +
      (10 / 1000000) * Real.pi := by
  let l := Real.pi / 2
  have hpos : 0 < l := by dsimp [l]; positivity
  have hl : -l ≤ l := by linarith
  let wt := fun t => 1 / D 1 t
  have hwt : ContinuousOn wt [[-l, l]] := by
    refine continuousOn_const.div (g := D 1) (continuous_D 1).continuousOn ?_
    intro t ht
    rw [uIcc_of_le hl] at ht
    have hd : 1 ≤ ‖zeta t + (1 : ℂ)‖ := D_arc 1 t (Or.inr rfl) (cos_arc ht)
    unfold D
    have hn : 0 < ‖zeta t + ((1 : ℝ) : ℂ)‖ := by simpa using (show 0 < ‖zeta t + (1 : ℂ)‖ by linarith)
    positivity
  have hwti : IntervalIntegrable wt volume (-l) l := hwt.intervalIntegrable
  have hwti' : (∫ t in (-l)..l, wt t) = 1 := by simpa [wt, l, D] using integral_weight_one
  let B := fun t => (zeta t * (cp b 219 100000000).eval (zeta t)).re
  have hB : Continuous B := Complex.continuous_re.comp
    (continuous_zeta.mul ((cp b 219 100000000).differentiable.continuous.comp continuous_zeta))
  let upper := fun t => (1 / 2 : ℝ) * ‖q 1 t‖ ^ 2 + (639 / 2500) * wt t -
    (2 * B t + 9009485 / 100000000) + 10 / 1000000
  have hq : Continuous (fun t => (1 / 2 : ℝ) * ‖q 1 t‖ ^ 2) := continuous_const.mul (((continuous_q 1).norm).pow 2)
  have hb : Continuous (fun t => 2 * B t + (9009485 / 100000000 : ℝ)) :=
    (hB.const_mul 2).add continuous_const
  have hu : IntervalIntegrable upper volume (-l) l :=
    ((hq.intervalIntegrable _ _).add (hwti.const_mul _)).sub (hb.intervalIntegrable _ _) |>.add
      (continuous_const.intervalIntegrable _ _)
  have hi := intervalIntegral.integral_mono_on hl (continuous_central.intervalIntegrable (-l) l) hu
    (fun t ht => by
      have he : upper t = central 1 t + 10 / 1000000 := by
        unfold upper central wt B
        rw [linear_one t (cos_arc ht)]
        ring
      rw [he]
      exact central_diff t (cos_arc ht))
  have huval : (∫ t in (-l)..l, upper t) =
      (1 / 2 : ℝ) * (∫ t in (-l)..l, ‖q 1 t‖ ^ 2) + 639 / 2500 -
      (2 * (∫ t in (-l)..l, B t) + (9009485 / 100000000) * Real.pi) +
      (10 / 1000000) * Real.pi := by
    unfold upper
    rw [intervalIntegral.integral_add
      (((hq.intervalIntegrable _ _).add (hwti.const_mul _)).sub (hb.intervalIntegrable _ _))
      (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_sub ((hq.intervalIntegrable _ _).add (hwti.const_mul _))
        (hb.intervalIntegrable _ _),
      intervalIntegral.integral_add (hq.intervalIntegrable _ _) (hwti.const_mul _),
      intervalIntegral.integral_add ((hB.const_mul _).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, hwti']
    dsimp [l]
    ring
  rw [huval] at hi
  have hL := half_linear_error
  rw [certL, abs_le] at hL
  have hb' : (∫ t in (-l)..l, B t) =
      ∫ t in (-l)..l, (zeta t * series 219 (coeffR b 100000000) (zeta t)).re := by
    unfold B
    simp_rw [eval_cp]
    rfl
  rw [hb'] at hi
  linarith [hL.1, half_c_bound]

theorem integral_bound : (∫ t in (-Real.pi)..Real.pi, integrand t) ≤ -6 / 100000 := by
  let l := Real.pi / 2
  have hp := Real.pi_pos
  have h₁ : -Real.pi ≤ -l := by dsimp [l]; linarith
  have h₂ : -l ≤ l := by dsimp [l]; linarith
  have h₃ : l ≤ Real.pi := by dsimp [l]; linarith
  have hA (a b : ℝ) : IntervalIntegrable integrand volume a b :=
    continuous_integrand.intervalIntegrable a b
  have hB (a b : ℝ) : IntervalIntegrable (linear rho) volume a b :=
    continuous_linear.intervalIntegrable a b
  have hC (a b : ℝ) : IntervalIntegrable E volume a b :=
    continuous_E.intervalIntegrable a b
  have hD (a b : ℝ) : IntervalIntegrable (central rho) volume a b :=
    continuous_central.intervalIntegrable a b
  have left := intervalIntegral.integral_mono_on h₁ (hA _ _) ((hB _ _).add (hC _ _))
    (fun t _ => bound_outside t)
  have mid := intervalIntegral.integral_mono_on h₂ (hA _ _) ((hB _ _).add (hD _ _))
    (fun t _ => bound_inside t)
  have right := intervalIntegral.integral_mono_on h₃ (hA _ _) ((hB _ _).add (hC _ _))
    (fun t _ => bound_outside t)
  rw [intervalIntegral.integral_add (hB _ _) (hC _ _)] at left right
  rw [intervalIntegral.integral_add (hB _ _) (hD _ _)] at mid
  have hsum {F : ℝ → ℝ} (hF : ∀ a b, IntervalIntegrable F volume a b) :
      (∫ t in (-Real.pi)..(-l), F t) + (∫ t in (-l)..l, F t) +
        (∫ t in l..Real.pi, F t) = ∫ t in (-Real.pi)..Real.pi, F t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hF _ _) (hF _ _),
      intervalIntegral.integral_add_adjacent_intervals (hF _ _) (hF _ _)]
  have ha := hsum hA
  have hb := hsum hB
  have hc := hsum hC
  rw [linear_average_zero] at hb
  linarith [full_bound, half_a_bound, central_bound, Real.pi_lt_four]

end Conjectures.Erdos.PoissonCertificate

open Conjectures.Erdos.PoissonCertificate in
theorem Conjectures.Erdos.SmoothTriplesPoissonCurveWitness : (by
  classical
  exact
    let ρ : ℝ := 999999 / 1000000
    let ζ := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)
    let g := fun z : ℂ => min (‖1+z‖-1) (((639 : ℝ)/1250 + ‖z‖^2)/2)
    let ok := fun f : Polynomial ℂ =>
      f.eval (-(ρ : ℂ)) = 0 ∧
      (∀ t : ℝ, ‖f.eval (ζ t)‖ ≤ 2 ∧ 1/10 ≤ ‖1 + f.eval (ζ t)‖) ∧
      (∫ t in (-Real.pi)..Real.pi,
        (1-ρ^2) * g (f.eval (ζ t)) / ‖ζ t + (ρ : ℂ)‖^2) ≤
          -2 * Real.pi / 100000000000
    ∃ f : Polynomial ℂ, ok f) := by
  change ∃ F : Polynomial ℂ, F.eval (-(rho : ℂ)) = 0 ∧
    (∀ t : ℝ, ‖F.eval (zeta t)‖ ≤ 2 ∧ 1 / 10 ≤ ‖1 + F.eval (zeta t)‖) ∧
    (∫ t in (-Real.pi)..Real.pi, (1 - rho ^ 2) * g (F.eval (zeta t)) / D rho t) ≤
      -2 * Real.pi / 100000000000
  refine ⟨f, f_eval_root, f_unit, ?_⟩
  simp_rw [mul_div_assoc]
  change (∫ t in (-Real.pi)..Real.pi, (1 - rho ^ 2) * integrand t) ≤ _
  rw [intervalIntegral.integral_const_mul]
  have hpos : 0 ≤ 1 - rho ^ 2 := by norm_num [rho]
  have h := mul_le_mul_of_nonneg_left integral_bound hpos
  norm_num [rho] at h ⊢
  linarith [Real.pi_lt_four]
