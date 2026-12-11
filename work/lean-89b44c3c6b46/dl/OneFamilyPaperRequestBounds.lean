import Collatz.Community.Ledger.TriplingMersenneSupport

/-! Exact coefficient bounds for the accepted paper request list.
The author's Huffman decoder is consumed unchanged through its private API.
Each concrete proof below decodes at most64 rows; earlier chunks are never
re-decoded by a list.drop or full-prefix split. Source-only until checked.
-/
namespace CollatzConjecture.OneFamilyPaperRequestBounds
open TriplingOneFamilySparseRequests TriplingMersenneSupport
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem chunk_count : chunks.length=295 := by decide +kernel

def decodeChunk (r : Nat × Nat × String) : List RequestRay :=
  readRows r.1 r.2.1 (unpack r.2.2)

def chunkOK (r : Nat × Nat × String) : Bool :=
  (decodeChunk r).all (rayOK 196609)

def checkAt (i : Nat) : Bool := chunkOK (chunks[i]!)

/-- A bounded-index composition rule. It is independent of the finite
Huffman computations, whose actual certificates are supplied below. -/
theorem paper_checked_of_all_checks
    (allChecked : ∀ i : Fin 295, checkAt i.val=true) :
    paperRequests.all (rayOK 196609)=true := by
  have checkedChunks : chunks.all chunkOK=true := by
    apply List.all_eq_true.mpr
    intro c mem
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
    have small : i<295 := by simpa only [chunk_count] using hi
    have checked := allChecked ⟨i,small⟩
    change chunkOK (chunks[i]!)=true at checked
    rw [getElem!_pos chunks i hi,eq] at checked
    exact checked
  change (initialRequests ++ chunks.flatMap decodeChunk).all (rayOK 196609)=true
  rw [List.all_append,List.all_flatMap]
  change (initialRequests.all (rayOK 196609) && chunks.all chunkOK)=true
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel,checkedChunks⟩

private theorem checked_000 : checkAt 0=true := by decide +kernel

private theorem checked_001 : checkAt 1=true := by decide +kernel

private theorem checked_002 : checkAt 2=true := by decide +kernel

private theorem checked_003 : checkAt 3=true := by decide +kernel

private theorem checked_004 : checkAt 4=true := by decide +kernel

private theorem checked_005 : checkAt 5=true := by decide +kernel

private theorem checked_006 : checkAt 6=true := by decide +kernel

private theorem checked_007 : checkAt 7=true := by decide +kernel

private theorem checked_008 : checkAt 8=true := by decide +kernel

private theorem checked_009 : checkAt 9=true := by decide +kernel

private theorem checked_010 : checkAt 10=true := by decide +kernel

private theorem checked_011 : checkAt 11=true := by decide +kernel

private theorem checked_012 : checkAt 12=true := by decide +kernel

private theorem checked_013 : checkAt 13=true := by decide +kernel

private theorem checked_014 : checkAt 14=true := by decide +kernel

private theorem checked_015 : checkAt 15=true := by decide +kernel

private theorem checked_016 : checkAt 16=true := by decide +kernel

private theorem checked_017 : checkAt 17=true := by decide +kernel

private theorem checked_018 : checkAt 18=true := by decide +kernel

private theorem checked_019 : checkAt 19=true := by decide +kernel

private theorem checked_020 : checkAt 20=true := by decide +kernel

private theorem checked_021 : checkAt 21=true := by decide +kernel

private theorem checked_022 : checkAt 22=true := by decide +kernel

private theorem checked_023 : checkAt 23=true := by decide +kernel

private theorem checked_024 : checkAt 24=true := by decide +kernel

private theorem checked_025 : checkAt 25=true := by decide +kernel

private theorem checked_026 : checkAt 26=true := by decide +kernel

private theorem checked_027 : checkAt 27=true := by decide +kernel

private theorem checked_028 : checkAt 28=true := by decide +kernel

private theorem checked_029 : checkAt 29=true := by decide +kernel

private theorem checked_030 : checkAt 30=true := by decide +kernel

private theorem checked_031 : checkAt 31=true := by decide +kernel

private theorem checked_032 : checkAt 32=true := by decide +kernel

private theorem checked_033 : checkAt 33=true := by decide +kernel

private theorem checked_034 : checkAt 34=true := by decide +kernel

private theorem checked_035 : checkAt 35=true := by decide +kernel

private theorem checked_036 : checkAt 36=true := by decide +kernel

private theorem checked_037 : checkAt 37=true := by decide +kernel

private theorem checked_038 : checkAt 38=true := by decide +kernel

private theorem checked_039 : checkAt 39=true := by decide +kernel

private theorem checked_040 : checkAt 40=true := by decide +kernel

private theorem checked_041 : checkAt 41=true := by decide +kernel

private theorem checked_042 : checkAt 42=true := by decide +kernel

private theorem checked_043 : checkAt 43=true := by decide +kernel

private theorem checked_044 : checkAt 44=true := by decide +kernel

private theorem checked_045 : checkAt 45=true := by decide +kernel

private theorem checked_046 : checkAt 46=true := by decide +kernel

private theorem checked_047 : checkAt 47=true := by decide +kernel

private theorem checked_048 : checkAt 48=true := by decide +kernel

private theorem checked_049 : checkAt 49=true := by decide +kernel

private theorem checked_050 : checkAt 50=true := by decide +kernel

private theorem checked_051 : checkAt 51=true := by decide +kernel

private theorem checked_052 : checkAt 52=true := by decide +kernel

private theorem checked_053 : checkAt 53=true := by decide +kernel

private theorem checked_054 : checkAt 54=true := by decide +kernel

private theorem checked_055 : checkAt 55=true := by decide +kernel

private theorem checked_056 : checkAt 56=true := by decide +kernel

private theorem checked_057 : checkAt 57=true := by decide +kernel

private theorem checked_058 : checkAt 58=true := by decide +kernel

private theorem checked_059 : checkAt 59=true := by decide +kernel

private theorem checked_060 : checkAt 60=true := by decide +kernel

private theorem checked_061 : checkAt 61=true := by decide +kernel

private theorem checked_062 : checkAt 62=true := by decide +kernel

private theorem checked_063 : checkAt 63=true := by decide +kernel

private theorem checked_064 : checkAt 64=true := by decide +kernel

private theorem checked_065 : checkAt 65=true := by decide +kernel

private theorem checked_066 : checkAt 66=true := by decide +kernel

private theorem checked_067 : checkAt 67=true := by decide +kernel

private theorem checked_068 : checkAt 68=true := by decide +kernel

private theorem checked_069 : checkAt 69=true := by decide +kernel

private theorem checked_070 : checkAt 70=true := by decide +kernel

private theorem checked_071 : checkAt 71=true := by decide +kernel

private theorem checked_072 : checkAt 72=true := by decide +kernel

private theorem checked_073 : checkAt 73=true := by decide +kernel

private theorem checked_074 : checkAt 74=true := by decide +kernel

private theorem checked_075 : checkAt 75=true := by decide +kernel

private theorem checked_076 : checkAt 76=true := by decide +kernel

private theorem checked_077 : checkAt 77=true := by decide +kernel

private theorem checked_078 : checkAt 78=true := by decide +kernel

private theorem checked_079 : checkAt 79=true := by decide +kernel

private theorem checked_080 : checkAt 80=true := by decide +kernel

private theorem checked_081 : checkAt 81=true := by decide +kernel

private theorem checked_082 : checkAt 82=true := by decide +kernel

private theorem checked_083 : checkAt 83=true := by decide +kernel

private theorem checked_084 : checkAt 84=true := by decide +kernel

private theorem checked_085 : checkAt 85=true := by decide +kernel

private theorem checked_086 : checkAt 86=true := by decide +kernel

private theorem checked_087 : checkAt 87=true := by decide +kernel

private theorem checked_088 : checkAt 88=true := by decide +kernel

private theorem checked_089 : checkAt 89=true := by decide +kernel

private theorem checked_090 : checkAt 90=true := by decide +kernel

private theorem checked_091 : checkAt 91=true := by decide +kernel

private theorem checked_092 : checkAt 92=true := by decide +kernel

private theorem checked_093 : checkAt 93=true := by decide +kernel

private theorem checked_094 : checkAt 94=true := by decide +kernel

private theorem checked_095 : checkAt 95=true := by decide +kernel

private theorem checked_096 : checkAt 96=true := by decide +kernel

private theorem checked_097 : checkAt 97=true := by decide +kernel

private theorem checked_098 : checkAt 98=true := by decide +kernel

private theorem checked_099 : checkAt 99=true := by decide +kernel

private theorem checked_100 : checkAt 100=true := by decide +kernel

private theorem checked_101 : checkAt 101=true := by decide +kernel

private theorem checked_102 : checkAt 102=true := by decide +kernel

private theorem checked_103 : checkAt 103=true := by decide +kernel

private theorem checked_104 : checkAt 104=true := by decide +kernel

private theorem checked_105 : checkAt 105=true := by decide +kernel

private theorem checked_106 : checkAt 106=true := by decide +kernel

private theorem checked_107 : checkAt 107=true := by decide +kernel

private theorem checked_108 : checkAt 108=true := by decide +kernel

private theorem checked_109 : checkAt 109=true := by decide +kernel

private theorem checked_110 : checkAt 110=true := by decide +kernel

private theorem checked_111 : checkAt 111=true := by decide +kernel

private theorem checked_112 : checkAt 112=true := by decide +kernel

private theorem checked_113 : checkAt 113=true := by decide +kernel

private theorem checked_114 : checkAt 114=true := by decide +kernel

private theorem checked_115 : checkAt 115=true := by decide +kernel

private theorem checked_116 : checkAt 116=true := by decide +kernel

private theorem checked_117 : checkAt 117=true := by decide +kernel

private theorem checked_118 : checkAt 118=true := by decide +kernel

private theorem checked_119 : checkAt 119=true := by decide +kernel

private theorem checked_120 : checkAt 120=true := by decide +kernel

private theorem checked_121 : checkAt 121=true := by decide +kernel

private theorem checked_122 : checkAt 122=true := by decide +kernel

private theorem checked_123 : checkAt 123=true := by decide +kernel

private theorem checked_124 : checkAt 124=true := by decide +kernel

private theorem checked_125 : checkAt 125=true := by decide +kernel

private theorem checked_126 : checkAt 126=true := by decide +kernel

private theorem checked_127 : checkAt 127=true := by decide +kernel

private theorem checked_128 : checkAt 128=true := by decide +kernel

private theorem checked_129 : checkAt 129=true := by decide +kernel

private theorem checked_130 : checkAt 130=true := by decide +kernel

private theorem checked_131 : checkAt 131=true := by decide +kernel

private theorem checked_132 : checkAt 132=true := by decide +kernel

private theorem checked_133 : checkAt 133=true := by decide +kernel

private theorem checked_134 : checkAt 134=true := by decide +kernel

private theorem checked_135 : checkAt 135=true := by decide +kernel

private theorem checked_136 : checkAt 136=true := by decide +kernel

private theorem checked_137 : checkAt 137=true := by decide +kernel

private theorem checked_138 : checkAt 138=true := by decide +kernel

private theorem checked_139 : checkAt 139=true := by decide +kernel

private theorem checked_140 : checkAt 140=true := by decide +kernel

private theorem checked_141 : checkAt 141=true := by decide +kernel

private theorem checked_142 : checkAt 142=true := by decide +kernel

private theorem checked_143 : checkAt 143=true := by decide +kernel

private theorem checked_144 : checkAt 144=true := by decide +kernel

private theorem checked_145 : checkAt 145=true := by decide +kernel

private theorem checked_146 : checkAt 146=true := by decide +kernel

private theorem checked_147 : checkAt 147=true := by decide +kernel

private theorem checked_148 : checkAt 148=true := by decide +kernel

private theorem checked_149 : checkAt 149=true := by decide +kernel

private theorem checked_150 : checkAt 150=true := by decide +kernel

private theorem checked_151 : checkAt 151=true := by decide +kernel

private theorem checked_152 : checkAt 152=true := by decide +kernel

private theorem checked_153 : checkAt 153=true := by decide +kernel

private theorem checked_154 : checkAt 154=true := by decide +kernel

private theorem checked_155 : checkAt 155=true := by decide +kernel

private theorem checked_156 : checkAt 156=true := by decide +kernel

private theorem checked_157 : checkAt 157=true := by decide +kernel

private theorem checked_158 : checkAt 158=true := by decide +kernel

private theorem checked_159 : checkAt 159=true := by decide +kernel

private theorem checked_160 : checkAt 160=true := by decide +kernel

private theorem checked_161 : checkAt 161=true := by decide +kernel

private theorem checked_162 : checkAt 162=true := by decide +kernel

private theorem checked_163 : checkAt 163=true := by decide +kernel

private theorem checked_164 : checkAt 164=true := by decide +kernel

private theorem checked_165 : checkAt 165=true := by decide +kernel

private theorem checked_166 : checkAt 166=true := by decide +kernel

private theorem checked_167 : checkAt 167=true := by decide +kernel

private theorem checked_168 : checkAt 168=true := by decide +kernel

private theorem checked_169 : checkAt 169=true := by decide +kernel

private theorem checked_170 : checkAt 170=true := by decide +kernel

private theorem checked_171 : checkAt 171=true := by decide +kernel

private theorem checked_172 : checkAt 172=true := by decide +kernel

private theorem checked_173 : checkAt 173=true := by decide +kernel

private theorem checked_174 : checkAt 174=true := by decide +kernel

private theorem checked_175 : checkAt 175=true := by decide +kernel

private theorem checked_176 : checkAt 176=true := by decide +kernel

private theorem checked_177 : checkAt 177=true := by decide +kernel

private theorem checked_178 : checkAt 178=true := by decide +kernel

private theorem checked_179 : checkAt 179=true := by decide +kernel

private theorem checked_180 : checkAt 180=true := by decide +kernel

private theorem checked_181 : checkAt 181=true := by decide +kernel

private theorem checked_182 : checkAt 182=true := by decide +kernel

private theorem checked_183 : checkAt 183=true := by decide +kernel

private theorem checked_184 : checkAt 184=true := by decide +kernel

private theorem checked_185 : checkAt 185=true := by decide +kernel

private theorem checked_186 : checkAt 186=true := by decide +kernel

private theorem checked_187 : checkAt 187=true := by decide +kernel

private theorem checked_188 : checkAt 188=true := by decide +kernel

private theorem checked_189 : checkAt 189=true := by decide +kernel

private theorem checked_190 : checkAt 190=true := by decide +kernel

private theorem checked_191 : checkAt 191=true := by decide +kernel

private theorem checked_192 : checkAt 192=true := by decide +kernel

private theorem checked_193 : checkAt 193=true := by decide +kernel

private theorem checked_194 : checkAt 194=true := by decide +kernel

private theorem checked_195 : checkAt 195=true := by decide +kernel

private theorem checked_196 : checkAt 196=true := by decide +kernel

private theorem checked_197 : checkAt 197=true := by decide +kernel

private theorem checked_198 : checkAt 198=true := by decide +kernel

private theorem checked_199 : checkAt 199=true := by decide +kernel

private theorem checked_200 : checkAt 200=true := by decide +kernel

private theorem checked_201 : checkAt 201=true := by decide +kernel

private theorem checked_202 : checkAt 202=true := by decide +kernel

private theorem checked_203 : checkAt 203=true := by decide +kernel

private theorem checked_204 : checkAt 204=true := by decide +kernel

private theorem checked_205 : checkAt 205=true := by decide +kernel

private theorem checked_206 : checkAt 206=true := by decide +kernel

private theorem checked_207 : checkAt 207=true := by decide +kernel

private theorem checked_208 : checkAt 208=true := by decide +kernel

private theorem checked_209 : checkAt 209=true := by decide +kernel

private theorem checked_210 : checkAt 210=true := by decide +kernel

private theorem checked_211 : checkAt 211=true := by decide +kernel

private theorem checked_212 : checkAt 212=true := by decide +kernel

private theorem checked_213 : checkAt 213=true := by decide +kernel

private theorem checked_214 : checkAt 214=true := by decide +kernel

private theorem checked_215 : checkAt 215=true := by decide +kernel

private theorem checked_216 : checkAt 216=true := by decide +kernel

private theorem checked_217 : checkAt 217=true := by decide +kernel

private theorem checked_218 : checkAt 218=true := by decide +kernel

private theorem checked_219 : checkAt 219=true := by decide +kernel

private theorem checked_220 : checkAt 220=true := by decide +kernel

private theorem checked_221 : checkAt 221=true := by decide +kernel

private theorem checked_222 : checkAt 222=true := by decide +kernel

private theorem checked_223 : checkAt 223=true := by decide +kernel

private theorem checked_224 : checkAt 224=true := by decide +kernel

private theorem checked_225 : checkAt 225=true := by decide +kernel

private theorem checked_226 : checkAt 226=true := by decide +kernel

private theorem checked_227 : checkAt 227=true := by decide +kernel

private theorem checked_228 : checkAt 228=true := by decide +kernel

private theorem checked_229 : checkAt 229=true := by decide +kernel

private theorem checked_230 : checkAt 230=true := by decide +kernel

private theorem checked_231 : checkAt 231=true := by decide +kernel

private theorem checked_232 : checkAt 232=true := by decide +kernel

private theorem checked_233 : checkAt 233=true := by decide +kernel

private theorem checked_234 : checkAt 234=true := by decide +kernel

private theorem checked_235 : checkAt 235=true := by decide +kernel

private theorem checked_236 : checkAt 236=true := by decide +kernel

private theorem checked_237 : checkAt 237=true := by decide +kernel

private theorem checked_238 : checkAt 238=true := by decide +kernel

private theorem checked_239 : checkAt 239=true := by decide +kernel

private theorem checked_240 : checkAt 240=true := by decide +kernel

private theorem checked_241 : checkAt 241=true := by decide +kernel

private theorem checked_242 : checkAt 242=true := by decide +kernel

private theorem checked_243 : checkAt 243=true := by decide +kernel

private theorem checked_244 : checkAt 244=true := by decide +kernel

private theorem checked_245 : checkAt 245=true := by decide +kernel

private theorem checked_246 : checkAt 246=true := by decide +kernel

private theorem checked_247 : checkAt 247=true := by decide +kernel

private theorem checked_248 : checkAt 248=true := by decide +kernel

private theorem checked_249 : checkAt 249=true := by decide +kernel

private theorem checked_250 : checkAt 250=true := by decide +kernel

private theorem checked_251 : checkAt 251=true := by decide +kernel

private theorem checked_252 : checkAt 252=true := by decide +kernel

private theorem checked_253 : checkAt 253=true := by decide +kernel

private theorem checked_254 : checkAt 254=true := by decide +kernel

private theorem checked_255 : checkAt 255=true := by decide +kernel

private theorem checked_256 : checkAt 256=true := by decide +kernel

private theorem checked_257 : checkAt 257=true := by decide +kernel

private theorem checked_258 : checkAt 258=true := by decide +kernel

private theorem checked_259 : checkAt 259=true := by decide +kernel

private theorem checked_260 : checkAt 260=true := by decide +kernel

private theorem checked_261 : checkAt 261=true := by decide +kernel

private theorem checked_262 : checkAt 262=true := by decide +kernel

private theorem checked_263 : checkAt 263=true := by decide +kernel

private theorem checked_264 : checkAt 264=true := by decide +kernel

private theorem checked_265 : checkAt 265=true := by decide +kernel

private theorem checked_266 : checkAt 266=true := by decide +kernel

private theorem checked_267 : checkAt 267=true := by decide +kernel

private theorem checked_268 : checkAt 268=true := by decide +kernel

private theorem checked_269 : checkAt 269=true := by decide +kernel

private theorem checked_270 : checkAt 270=true := by decide +kernel

private theorem checked_271 : checkAt 271=true := by decide +kernel

private theorem checked_272 : checkAt 272=true := by decide +kernel

private theorem checked_273 : checkAt 273=true := by decide +kernel

private theorem checked_274 : checkAt 274=true := by decide +kernel

private theorem checked_275 : checkAt 275=true := by decide +kernel

private theorem checked_276 : checkAt 276=true := by decide +kernel

private theorem checked_277 : checkAt 277=true := by decide +kernel

private theorem checked_278 : checkAt 278=true := by decide +kernel

private theorem checked_279 : checkAt 279=true := by decide +kernel

private theorem checked_280 : checkAt 280=true := by decide +kernel

private theorem checked_281 : checkAt 281=true := by decide +kernel

private theorem checked_282 : checkAt 282=true := by decide +kernel

private theorem checked_283 : checkAt 283=true := by decide +kernel

private theorem checked_284 : checkAt 284=true := by decide +kernel

private theorem checked_285 : checkAt 285=true := by decide +kernel

private theorem checked_286 : checkAt 286=true := by decide +kernel

private theorem checked_287 : checkAt 287=true := by decide +kernel

private theorem checked_288 : checkAt 288=true := by decide +kernel

private theorem checked_289 : checkAt 289=true := by decide +kernel

private theorem checked_290 : checkAt 290=true := by decide +kernel

private theorem checked_291 : checkAt 291=true := by decide +kernel

private theorem checked_292 : checkAt 292=true := by decide +kernel

private theorem checked_293 : checkAt 293=true := by decide +kernel

private theorem checked_294 : checkAt 294=true := by decide +kernel

private theorem all_checked (i : Fin 295) : checkAt i.val=true := by
  fin_cases i
  · exact checked_000
  · exact checked_001
  · exact checked_002
  · exact checked_003
  · exact checked_004
  · exact checked_005
  · exact checked_006
  · exact checked_007
  · exact checked_008
  · exact checked_009
  · exact checked_010
  · exact checked_011
  · exact checked_012
  · exact checked_013
  · exact checked_014
  · exact checked_015
  · exact checked_016
  · exact checked_017
  · exact checked_018
  · exact checked_019
  · exact checked_020
  · exact checked_021
  · exact checked_022
  · exact checked_023
  · exact checked_024
  · exact checked_025
  · exact checked_026
  · exact checked_027
  · exact checked_028
  · exact checked_029
  · exact checked_030
  · exact checked_031
  · exact checked_032
  · exact checked_033
  · exact checked_034
  · exact checked_035
  · exact checked_036
  · exact checked_037
  · exact checked_038
  · exact checked_039
  · exact checked_040
  · exact checked_041
  · exact checked_042
  · exact checked_043
  · exact checked_044
  · exact checked_045
  · exact checked_046
  · exact checked_047
  · exact checked_048
  · exact checked_049
  · exact checked_050
  · exact checked_051
  · exact checked_052
  · exact checked_053
  · exact checked_054
  · exact checked_055
  · exact checked_056
  · exact checked_057
  · exact checked_058
  · exact checked_059
  · exact checked_060
  · exact checked_061
  · exact checked_062
  · exact checked_063
  · exact checked_064
  · exact checked_065
  · exact checked_066
  · exact checked_067
  · exact checked_068
  · exact checked_069
  · exact checked_070
  · exact checked_071
  · exact checked_072
  · exact checked_073
  · exact checked_074
  · exact checked_075
  · exact checked_076
  · exact checked_077
  · exact checked_078
  · exact checked_079
  · exact checked_080
  · exact checked_081
  · exact checked_082
  · exact checked_083
  · exact checked_084
  · exact checked_085
  · exact checked_086
  · exact checked_087
  · exact checked_088
  · exact checked_089
  · exact checked_090
  · exact checked_091
  · exact checked_092
  · exact checked_093
  · exact checked_094
  · exact checked_095
  · exact checked_096
  · exact checked_097
  · exact checked_098
  · exact checked_099
  · exact checked_100
  · exact checked_101
  · exact checked_102
  · exact checked_103
  · exact checked_104
  · exact checked_105
  · exact checked_106
  · exact checked_107
  · exact checked_108
  · exact checked_109
  · exact checked_110
  · exact checked_111
  · exact checked_112
  · exact checked_113
  · exact checked_114
  · exact checked_115
  · exact checked_116
  · exact checked_117
  · exact checked_118
  · exact checked_119
  · exact checked_120
  · exact checked_121
  · exact checked_122
  · exact checked_123
  · exact checked_124
  · exact checked_125
  · exact checked_126
  · exact checked_127
  · exact checked_128
  · exact checked_129
  · exact checked_130
  · exact checked_131
  · exact checked_132
  · exact checked_133
  · exact checked_134
  · exact checked_135
  · exact checked_136
  · exact checked_137
  · exact checked_138
  · exact checked_139
  · exact checked_140
  · exact checked_141
  · exact checked_142
  · exact checked_143
  · exact checked_144
  · exact checked_145
  · exact checked_146
  · exact checked_147
  · exact checked_148
  · exact checked_149
  · exact checked_150
  · exact checked_151
  · exact checked_152
  · exact checked_153
  · exact checked_154
  · exact checked_155
  · exact checked_156
  · exact checked_157
  · exact checked_158
  · exact checked_159
  · exact checked_160
  · exact checked_161
  · exact checked_162
  · exact checked_163
  · exact checked_164
  · exact checked_165
  · exact checked_166
  · exact checked_167
  · exact checked_168
  · exact checked_169
  · exact checked_170
  · exact checked_171
  · exact checked_172
  · exact checked_173
  · exact checked_174
  · exact checked_175
  · exact checked_176
  · exact checked_177
  · exact checked_178
  · exact checked_179
  · exact checked_180
  · exact checked_181
  · exact checked_182
  · exact checked_183
  · exact checked_184
  · exact checked_185
  · exact checked_186
  · exact checked_187
  · exact checked_188
  · exact checked_189
  · exact checked_190
  · exact checked_191
  · exact checked_192
  · exact checked_193
  · exact checked_194
  · exact checked_195
  · exact checked_196
  · exact checked_197
  · exact checked_198
  · exact checked_199
  · exact checked_200
  · exact checked_201
  · exact checked_202
  · exact checked_203
  · exact checked_204
  · exact checked_205
  · exact checked_206
  · exact checked_207
  · exact checked_208
  · exact checked_209
  · exact checked_210
  · exact checked_211
  · exact checked_212
  · exact checked_213
  · exact checked_214
  · exact checked_215
  · exact checked_216
  · exact checked_217
  · exact checked_218
  · exact checked_219
  · exact checked_220
  · exact checked_221
  · exact checked_222
  · exact checked_223
  · exact checked_224
  · exact checked_225
  · exact checked_226
  · exact checked_227
  · exact checked_228
  · exact checked_229
  · exact checked_230
  · exact checked_231
  · exact checked_232
  · exact checked_233
  · exact checked_234
  · exact checked_235
  · exact checked_236
  · exact checked_237
  · exact checked_238
  · exact checked_239
  · exact checked_240
  · exact checked_241
  · exact checked_242
  · exact checked_243
  · exact checked_244
  · exact checked_245
  · exact checked_246
  · exact checked_247
  · exact checked_248
  · exact checked_249
  · exact checked_250
  · exact checked_251
  · exact checked_252
  · exact checked_253
  · exact checked_254
  · exact checked_255
  · exact checked_256
  · exact checked_257
  · exact checked_258
  · exact checked_259
  · exact checked_260
  · exact checked_261
  · exact checked_262
  · exact checked_263
  · exact checked_264
  · exact checked_265
  · exact checked_266
  · exact checked_267
  · exact checked_268
  · exact checked_269
  · exact checked_270
  · exact checked_271
  · exact checked_272
  · exact checked_273
  · exact checked_274
  · exact checked_275
  · exact checked_276
  · exact checked_277
  · exact checked_278
  · exact checked_279
  · exact checked_280
  · exact checked_281
  · exact checked_282
  · exact checked_283
  · exact checked_284
  · exact checked_285
  · exact checked_286
  · exact checked_287
  · exact checked_288
  · exact checked_289
  · exact checked_290
  · exact checked_291
  · exact checked_292
  · exact checked_293
  · exact checked_294

/-- All18822 concrete request occurrences satisfy the literal rayOK guards. -/
theorem paper_checked : paperRequests.all (rayOK 196609)=true :=
  paper_checked_of_all_checks all_checked

/-- Unconditional positive-cofactor and zero-cofactor bounds, on the exact
accepted paperRequests object. No source-rule or sparse-reduction premise. -/
theorem paper_ray_bounds : RayBounds paperRequests 196609 :=
  bounds_of_checked paper_checked

#print axioms paper_checked
#print axioms paper_ray_bounds
end CollatzConjecture.OneFamilyPaperRequestBounds
