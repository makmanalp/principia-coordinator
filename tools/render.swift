// Render chosen pages of a PDF to PNG with PDFKit (render only; nothing in the PDF is executed or followed).
// usage: render <file.pdf> <outdir> <dpi> <maxpx> <page,page,...>   (1-based pages; prints one PNG path per line)
// `./p lib render` compiles and calls this.
import Foundation
import PDFKit
import AppKit

let a = CommandLine.arguments
guard a.count == 6, let doc = PDFDocument(url: URL(fileURLWithPath: a[1])), let dpi = Double(a[3]), let maxpx = Double(a[4]) else {
    FileHandle.standardError.write("usage: render <file.pdf> <outdir> <dpi> <maxpx> <pages>\n".data(using: .utf8)!); exit(2)
}
print("pages \(doc.pageCount)")
for tok in a[5].split(separator: ",") {
    guard let n = Int(tok) else { continue }
    guard n >= 1, n <= doc.pageCount, let page = doc.page(at: n - 1) else {
        FileHandle.standardError.write("page \(n) out of range (1-\(doc.pageCount))\n".data(using: .utf8)!); exit(3)
    }
    let box = page.bounds(for: .mediaBox)
    var s = CGFloat(dpi / 72.0)
    s = min(s, CGFloat(maxpx) / max(box.width, box.height))
    let w = Int(box.width * s), h = Int(box.height * s)
    guard let ctx = CGContext(data: nil, width: w, height: h, bitsPerComponent: 8, bytesPerRow: 0,
                              space: CGColorSpaceCreateDeviceRGB(), bitmapInfo: CGImageAlphaInfo.premultipliedLast.rawValue) else { exit(4) }
    ctx.setFillColor(CGColor(red: 1, green: 1, blue: 1, alpha: 1))
    ctx.fill(CGRect(x: 0, y: 0, width: w, height: h))
    ctx.scaleBy(x: s, y: s)
    ctx.translateBy(x: -box.origin.x, y: -box.origin.y)
    page.draw(with: .mediaBox, to: ctx)
    guard let cg = ctx.makeImage(),
          let png = NSBitmapImageRep(cgImage: cg).representation(using: .png, properties: [:]) else { exit(5) }
    let out = URL(fileURLWithPath: a[2]).appendingPathComponent(String(format: "page-%03d.png", n))
    try png.write(to: out)
    print(out.path)
}
